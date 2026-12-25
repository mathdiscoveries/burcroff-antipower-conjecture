/*
 * apsearch.c: exhaustive search for words with no k-power and no r-antipower.
 *
 * Words are enumerated up to renaming of letters, as restricted growth
 * strings (the first letter is 0 and each new letter is the least unused
 * one), with at most ALPHA distinct letters.  The search extends a word one
 * letter at a time on the right and keeps a prefix only when no window that
 * ends at its last letter is a k-power or an r-antipower, so every node of
 * the tree is an avoiding word and every avoiding word of length at most N
 * (up to renaming) is a node exactly once.  The program prints, for every
 * length L <= N, the number of such words, which settles N_alpha(k, r):
 * the threshold is the least L with no word.
 *
 * Equalities are read from run[d][j], the number of consecutive positions
 * u <= j with w[u] == w[u - d].  A k-power with blocks of length m ends at j
 * exactly when run[m][j] >= (k - 1) m, and blocks a < b of an r-block window
 * starting at s are equal exactly when run[(b - a) m][s + (b + 1) m - 1] >= m.
 *
 * Parallel use: -d D -i I -P P processes only the depth-D prefixes whose
 * index (in search order) is I modulo P; lengths up to D are counted by
 * part 0 alone, so the counts of the P parts add up to the full search.
 *
 * Build: cc -O2 -o apsearch apsearch.c
 */

#include <getopt.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 128

static int n, k, r, alpha, depth = 0, part = 0, parts = 1, print_words = 0;
static int report_len = 0; /* length whose words are printed and tallied */
static unsigned char w[MAXN];
static int run[MAXN][MAXN]; /* run[d][j] */
static unsigned long long count[MAXN + 1];
static unsigned long long prefix_index = 0;
static unsigned long long letters_hist[MAXN + 1]; /* words of length
                                                    report_len by letters */

static int avoids_at(int j) {
  int len = j + 1;
  for (int d = 1; d <= j; d++)
    run[d][j] = (w[j] == w[j - d]) ? (j - 1 >= d ? run[d][j - 1] : 0) + 1 : 0;
  for (int m = 1; k * m <= len; m++)
    if (run[m][j] >= (k - 1) * m) return 0; /* k-power ending at j */
  for (int m = 1; r * m <= len; m++) {
    int s = len - r * m, distinct = 1;
    for (int a = 0; a < r && distinct; a++)
      for (int b = a + 1; b < r; b++)
        if (run[(b - a) * m][s + (b + 1) * m - 1] >= m) { distinct = 0; break; }
    if (distinct) return 0; /* r-antipower ending at j */
  }
  return 1;
}

static void dfs(int j, int used) {
  if (j == depth && parts > 1) {
    if (prefix_index++ % parts != (unsigned long long)part) return;
  }
  if (j == report_len) {
    letters_hist[used]++;
    if (print_words) {
      printf("word ");
      for (int t = 0; t < j; t++) putchar('a' + w[t]);
      putchar('\n');
    }
  }
  if (j == n) return;
  int lim = used < alpha ? used : alpha - 1;
  for (int c = 0; c <= lim; c++) {
    w[j] = (unsigned char)c;
    if (!avoids_at(j)) continue;
    if (j + 1 > depth || part == 0 || parts == 1) count[j + 1]++;
    dfs(j + 1, used + (c == used));
  }
}

static void usage(void) {
  fprintf(stderr,
          "usage: apsearch -n N -k K -r R -a ALPHA [-d D -i I -P P] [-w]\n"
          "  -n, --length N     longest word length searched\n"
          "  -k, --power K      forbidden power order\n"
          "  -r, --antipower R  forbidden antipower order\n"
          "  -a, --alphabet A   at most A distinct letters (A >= N: any)\n"
          "  -d, --depth D      split depth for parallel parts\n"
          "  -i, --index I      part index in 0..P-1\n"
          "  -P, --parts P      number of parts\n"
          "  -L, --report L     tally (and with -w print) the words of length L\n"
          "                     (default N)\n"
          "  -w, --words        print the tallied words\n"
          "  -h, --help         this help\n");
}

int main(int argc, char **argv) {
  static struct option opts[] = {
      {"length", required_argument, 0, 'n'},
      {"power", required_argument, 0, 'k'},
      {"antipower", required_argument, 0, 'r'},
      {"alphabet", required_argument, 0, 'a'},
      {"depth", required_argument, 0, 'd'},
      {"index", required_argument, 0, 'i'},
      {"parts", required_argument, 0, 'P'},
      {"report", required_argument, 0, 'L'},
      {"words", no_argument, 0, 'w'},
      {"help", no_argument, 0, 'h'},
      {0, 0, 0, 0}};
  int c;
  n = k = r = alpha = 0;
  while ((c = getopt_long(argc, argv, "n:k:r:a:d:i:P:L:wh", opts, 0)) != -1) {
    switch (c) {
      case 'n': n = atoi(optarg); break;
      case 'k': k = atoi(optarg); break;
      case 'r': r = atoi(optarg); break;
      case 'a': alpha = atoi(optarg); break;
      case 'd': depth = atoi(optarg); break;
      case 'i': part = atoi(optarg); break;
      case 'P': parts = atoi(optarg); break;
      case 'L': report_len = atoi(optarg); break;
      case 'w': print_words = 1; break;
      default: usage(); return c == 'h' ? 0 : 2;
    }
  }
  if (n < 1 || n >= MAXN || k < 1 || r < 2 || alpha < 1 || parts < 1 ||
      part < 0 || part >= parts || depth < 0 || depth > n) {
    usage();
    return 2;
  }
  if (report_len == 0) report_len = n;
  if (report_len < depth || report_len > n) {
    usage();
    return 2;
  }
  memset(count, 0, sizeof count);
  dfs(0, 0);
  unsigned long long nodes = 0;
  for (int L = 1; L <= n; L++) nodes += count[L];
  printf("apsearch n=%d k=%d r=%d alphabet=%d part=%d/%d depth=%d report=%d\n",
         n, k, r, alpha, part, parts, depth, report_len);
  printf("nodes %llu\n", nodes);
  printf("counts");
  for (int L = 1; L <= n; L++) printf(" %llu", count[L]);
  printf("\nletters");
  for (int u = 1; u <= n && u <= alpha; u++) printf(" %llu", letters_hist[u]);
  printf("\n");
  return 0;
}

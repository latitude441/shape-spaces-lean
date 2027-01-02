# Two readings of the main statements

Lean checks proofs. It cannot say whether a Lean statement says what the paper says. For the ten main statements two AI readers from different makers compared the printed text with the Lean statement. They did not see the proofs. The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements. No person has signed the two readings. Two readings of this kind can miss a fault that both readers share.

**The statements.** Theorems A, B, C, D and E, Corollaries 1.1 to 1.4 and Theorem 8.9, in the forms of `AuditExtra/Challenge.lean`.

**What a reader saw** (`ITEMS-1.txt`, `ITEMS-2.txt`, `ITEMS-3.txt`). There are 27 items. Each item has the printed text, a Lean statement, and the definitions that the statement uses, down to Mathlib. The names of our definitions are replaced by D1, D2 and so on, so that a name cannot suggest a meaning. The comments are left out. Ten items are the ten statements. Ten are the same statements in another form with the same meaning. Seven are statements that we changed on purpose, so that they no longer say what is printed. The readers knew that there were changed items, but not which ones and not how many. They were asked for one verdict for each item, MATCH or MISMATCH, with the clause that differs. The first lines of the files, with the task and the names of the files to write, are left out here.

**The result** (`VERDICTS.tsv`, which also has the answer key).

| | Reader 1 (a Claude model, Anthropic) | Reader 2 (a GPT model in Codex, OpenAI) |
|---|---|---|
| changed items marked MISMATCH | 7 of 7 | 7 of 7 |
| rewritten items marked MATCH | 10 of 10 | 9 of 10 |
| original items marked MATCH | 10 of 10 | 9 of 10 |

`CLAUSE-TABLES.md` has the tables of reader 1: each printed clause beside the part of the Lean statement that says it.

**The one difference: Corollary 1.2.** Reader 2 marked both correct items of this corollary MISMATCH (I009 and I027), for one reason. The corollary is printed for the data "as in Theorem D": a dimension $d\ge4$ and a basic set with an action by basic maps. The Lean statement does not have these hypotheses. It holds for each dimension and each topological space with an action, for which there are a polytope and realizations with the properties (i), (ii) and (iv) of Theorem D. So it has fewer hypotheses than the print, and it implies the print. Reader 1 noted the same difference and wrote MATCH. We did not change the statement.

**The first round.** There was an earlier round with the same 27 items and one reader, another run of the GPT model. The items had less text: the conventions that the paper states outside its theorems, a line on how Lean defines a structure, and the text of Theorem D in the items on Corollary 1.2 were missing. This reader marked all 7 changed items, but it also marked 3 originals and 4 rewritten items, on Theorems A, B and D and on Corollary 1.2. Its reasons were these missing texts, for example that the item did not say that a complex is finite. We added the texts and gave the items to two new readers. The added texts were chosen after the first verdicts were known. The last two columns of `VERDICTS.tsv` have the verdicts of the first round.

**Who wrote the statements.** AI systems, among them Claude models, wrote the Lean statements. Reader 1 is a fresh run of a Claude model that had not seen the files before.

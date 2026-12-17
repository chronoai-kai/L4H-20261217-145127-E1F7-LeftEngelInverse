# Can a left Engel element have an inverse that is not left Engel?

## Original statement

Is there a group $G$ with a left Engel element $a$ for which $a^{-1}$ is not left Engel?

## Source or original work

A. Abdollahi posed Problem 17.9 in the Kourovka Notebook. His survey fixes the commutator convention. The catalog record is by Bespoke Labs.

## Definitions and assumptions

Put $E_0(x,a)=x$ and $E_{n+1}(x,a)=E_n(x,a)^{-1}a^{-1}E_n(x,a)a$. The element $a$ is left Engel if for every $x$ in $G$ some nonnegative integer $n$ satisfies $E_n(x,a)=1$. The integer may depend on $x$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Kourovka problem 17.9 (main)

https://raw.githubusercontent.com/bespokelabsai/conjecture-bench/8d494791ace5894b860585d67ba8e69dbfed6376/problems/extended-catalog/kourovka-notebook/kourovka-main-17-009.json

File SHA-256: c6cd5a159acf08f3eaf2f8d444ed852cc59a533ba6bf4605592c4636b3e52d61

ConjectureBench, kourovka-main-17-009, statement.text, lines 1 and 2 before the signature

Is there a group containing a left Engel element whose inverse is not a left
Engel element?

/-! Paper §3.1 running example, in core syntax (no Mathlib). Expected `collectElems` totals over
    type + value: `Sort` 4, `And` 2, `And.right` 1. -/
theorem simple_lemma {A B : Prop} : A ∧ B → B :=
  fun h : A ∧ B => And.right h

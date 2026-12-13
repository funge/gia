namespace GeneralizedIntervalArithmetic.GradientLine

inductive Coord (n h k : Nat) where
  | weight₁ (j : Fin h) (i : Fin n)
  | bias₁ (j : Fin h)
  | weight₂ (l : Fin k) (j : Fin h)
  | bias₂ (l : Fin k)
  | output (l : Fin k)
  | bias

end GeneralizedIntervalArithmetic.GradientLine

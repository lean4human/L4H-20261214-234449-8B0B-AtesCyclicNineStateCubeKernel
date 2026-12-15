-- trureturing-ref: 47e078ebe06494c338b834320ab1e9f79e911982
import Target
import D5.S3.FiniteGroups.CosetActions.AtesC9Kernel

open D5.S3.FiniteGroups.CosetActions.AtesC9Kernel

private theorem atesC9Relators_eq (invert : Bool) (a b : Fin 3) :
    atesC9Relators (atesC9Output invert a b) = relators invert a b := by
  apply Set.ext
  intro word
  change AtesC9Relator (atesC9Output invert a b) word ↔ Relator invert a b word
  constructor
  · intro h
    cases h with
    | zero => exact Relator.zero
    | add g h => exact Relator.add g h
    | cross i g => exact Relator.cross i g
    | cube i => exact Relator.cube i
  · intro h
    cases h with
    | zero => exact AtesC9Relator.zero
    | add g h => exact AtesC9Relator.add g h
    | cross i g => exact AtesC9Relator.cross i g
    | cube i => exact AtesC9Relator.cube i

theorem wishpool_solution : wishpool_target_prop := by
  intro θ
  constructor
  · exact problem71b_family_iff θ
  · rintro ⟨invert, a, b⟩ hθ g
    subst θ
    change ((PresentedGroup.of (.inl g) :
      PresentedGroup (atesC9Relators (atesC9Output invert a b))) = 1) ↔
      (if invert then atesC9Reduction g = 0 else g = 0)
    have h := congrArg
      (fun rels : Set (FreeGroup AtesC9Generator) =>
        (PresentedGroup.of (.inl g) : PresentedGroup rels) = 1)
      (atesC9Relators_eq invert a b)
    rw [h]
    exact ates71b_c9 invert a b (Multiplicative.ofAdd g)

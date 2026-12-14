import Mathlib

open Function

def atesC9Reduction : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

def atesC9Representative (i : ZMod 3) : ZMod 9 := i.val

def atesC9BaseOutput (invert : Bool) (a b : Fin 3) (g : ZMod 9) : ZMod 9 :=
  let i := atesC9Reduction g
  let offset : ZMod 9 :=
    if i = 0 then 0
    else if i = 1 then 2 + 3 * (a.val : ZMod 9)
    else 1 + 3 * (b.val : ZMod 9)
  let h := g - atesC9Representative i
  offset + (if invert then -h else h)

def atesC9Output (invert : Bool) (a b : Fin 3) (i : ZMod 3) (g : ZMod 9) : ZMod 9 :=
  atesC9BaseOutput invert a b (atesC9Representative i + g) -
    atesC9BaseOutput invert a b (atesC9Representative i)

def atesC9Branch (θ : ZMod 3 → ZMod 9 → ZMod 9) : Prop :=
  (∀ i, Function.Bijective (θ i)) ∧
    (∀ i g h, θ i (g + h) = θ i g + θ (i + atesC9Reduction g) h) ∧
    (∃ g, atesC9Reduction (θ 0 g) ≠ atesC9Reduction g) ∧
    (∃ i, (θ i)^[3] ≠ id)

abbrev AtesC9Generator := Sum (ZMod 9) (ZMod 3)

abbrev atesC9A (g : ZMod 9) : FreeGroup AtesC9Generator := FreeGroup.of (.inl g)
abbrev atesC9X (i : ZMod 3) : FreeGroup AtesC9Generator := FreeGroup.of (.inr i)

inductive AtesC9Relator (θ : ZMod 3 → ZMod 9 → ZMod 9) :
    FreeGroup AtesC9Generator → Prop
  | zero : AtesC9Relator θ (atesC9A 0)
  | add (g h : ZMod 9) :
      AtesC9Relator θ ((atesC9A g * atesC9A h) * (atesC9A (g + h))⁻¹)
  | cross (i : ZMod 3) (g : ZMod 9) :
      AtesC9Relator θ
        ((atesC9X i * atesC9A g) * (atesC9A (θ i g) * atesC9X (i + atesC9Reduction g))⁻¹)
  | cube (i : ZMod 3) : AtesC9Relator θ (atesC9X i ^ 3)

def atesC9Relators (θ : ZMod 3 → ZMod 9 → ZMod 9) : Set (FreeGroup AtesC9Generator) :=
  {word | AtesC9Relator θ word}

abbrev AtesC9M3 (θ : ZMod 3 → ZMod 9 → ZMod 9) := PresentedGroup (atesC9Relators θ)

def atesC9Iota (θ : ZMod 3 → ZMod 9 → ZMod 9) : Multiplicative (ZMod 9) →* AtesC9M3 θ where
  toFun g := PresentedGroup.of (.inl g.toAdd)
  map_one' := PresentedGroup.one_of_mem (rels := atesC9Relators θ) AtesC9Relator.zero
  map_mul' g h := by
    have hr := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := atesC9Relators θ)
      (AtesC9Relator.add g.toAdd h.toAdd)
    change (PresentedGroup.of (.inl (g.toAdd + h.toAdd)) : AtesC9M3 θ) =
      PresentedGroup.of (.inl g.toAdd) * PresentedGroup.of (.inl h.toAdd)
    simpa only [PresentedGroup.of, map_mul] using hr.symm

def wishpool_target_prop : Prop :=
  ∀ θ : ZMod 3 → ZMod 9 → ZMod 9,
    (atesC9Branch θ ↔ ∃! p : Bool × Fin 3 × Fin 3, θ = atesC9Output p.1 p.2.1 p.2.2) ∧
    (∀ p : Bool × Fin 3 × Fin 3, θ = atesC9Output p.1 p.2.1 p.2.2 →
      ∀ g : ZMod 9, atesC9Iota θ (Multiplicative.ofAdd g) = 1 ↔
        (if p.1 then atesC9Reduction g = 0 else g = 0))

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Season
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Phase

/-! Register the comparison for the countable set of angular steps
and every possible choice of subdivision depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Set

theorem Requires.imp {A : Prop} {P : (ℝ × ℝ → ℝ) → Prop}
    (h : A → Requires P) : Requires (fun t => A → P t) := by
  by_cases ha : A
  · exact (h ha).mono fun _ hp _ => hp
  exact ⟨fun _ => ∅,fun _ _ => ⟨countable_empty,by simp⟩,fun _ _ h' => (ha h').elim⟩

def step (n : ℕ) (e : Bool) := if e then 2*Loop.arc n else Loop.arc n

def Clock (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ (n i : ℕ) (e : Bool) (k : ℕ), step n e ∈ Ioc 0 (1/1000) → 1 ≤ k →
  ∀ F f, Congruence.Law F t → Congruence.Leg F t → Centered F t f →
    ∀ a b c A B, Bill F (step n e) k a b c A B →
      Bounds (price (fun j => 4*a j + b j) k (A+A+B) + c)
        (discrepancy F f (Reading.angle n i) (step n e) k)

theorem clock : Requires Clock := by
  unfold Clock
  refine Requires.all fun n => Requires.all fun i => Requires.all fun e =>
    Requires.all fun k => Requires.imp fun hh => Requires.imp fun hk => ?_
  exact Requires.estimate hh hk (Reading.angle n i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end

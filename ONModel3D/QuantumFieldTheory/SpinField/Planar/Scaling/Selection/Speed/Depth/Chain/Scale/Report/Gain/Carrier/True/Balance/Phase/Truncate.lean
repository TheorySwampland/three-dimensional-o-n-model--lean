module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Phase.Color

/-! A single residue depth preserves all comparisons over a given
site distance and has period at most twice this distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase

open Finset Filter
open scoped Classical

theorem locate (p L : ℕ) (h : p+1 ≤ 2*L) :
    ∃ n : ℕ, 2*L < period p n + 1 ∧ period p n + 1 ≤ 4*L := by
  have he : ∃ n : ℕ, 2*L < period p n + 1 := ⟨2*L,period_gt p _⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases hn : Nat.find he with
  | zero =>
    rw [period_succ,pow_zero,mul_one]
    omega
  | succ n =>
    have ht := le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega))
    rw [period_succ] at ht
    rw [period_succ,pow_succ,← mul_assoc]
    omega

theorem compare_lifts {p n : ℕ} {x y : Site}
    (hb : ∀ k, (y k - x k).natAbs < period p n + 1)
    (hxy : address p x < address p y) :
    address p (lift (residue (period p n) x)) < address p (lift (residue (period p n) y)) := by
  have he (z : Site) (k : ℕ) (hk : k ≤ n) :
      color p k (lift (residue (period p n) z)) = color p k z :=
    color_eq.mpr (restrict_residue hk (residue_lift _))
  change ∃ i, (∀ j, j < i → color p j x = color p j y) ∧ color p i x < color p i y at hxy
  obtain ⟨i,hi,hi'⟩ := hxy
  have hle : i ≤ n := by
    by_contra! hlt
    exact hi'.ne (congrArg (color p i) (separated p n x y hb (hi n hlt)))
  let r := fun z => lift (residue (period p n) z)
  change ∃ i, (∀ j, j < i → color p j (r x) = color p j (r y)) ∧
    color p i (r x) < color p i (r y)
  refine ⟨i,fun j hj => ?_,?_⟩
  · unfold r
    rw [he x j (hj.le.trans hle),he y j (hj.le.trans hle),hi j hj]
  · unfold r
    rwa [he x i hle,he y i hle]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Unique.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Smoothing

/-! Packet motion and finite covers for a thermal snapshot. The
comparison with a fixed pair of probability bumps requires only
separation of their centers. No scale covariance is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {U : Tail}
    {x y : Point 2}

theorem Snapshot.limsup_le_bump (h : Snapshot ν S z μ U) (k : ℕ) (hxy : x ≠ y)
    {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {r : ℝ} {p q : RealTest}, 0 < r → 2*r ≤ δ →
      IsUnitBumpAt p x r → IsUnitBumpAt q y r →
      limsup (fun j => repeated μ k (f j) (g j)) atTop ≤ repeated μ k p q + C*(2*r) := by
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun j => repeated μ k (f j) (g j)) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun j =>
      h.repeated_nonneg (hf.window j) (hg.window j) k)
  obtain ⟨δ,C,hδ,hc⟩ := Collision.Split.limsup_le_bump h.regular.products h.translation
    Collision.Split.smoothing h.comparison k hxy hf hg hb
  refine ⟨δ,max 1 C,hδ,zero_lt_one.trans_le (le_max_left ..),fun hr hd hp hq => ?_⟩
  exact (hc hr hd hp hq).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

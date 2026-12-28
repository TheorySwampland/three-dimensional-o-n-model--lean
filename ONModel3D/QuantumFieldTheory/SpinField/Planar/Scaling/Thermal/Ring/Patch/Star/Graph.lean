module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Observable

/-! Append two finite stars to the original graph. Every spoke is
kept, including the constant loop at the chosen centre of each star. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian FixedCenter.Four
open Lattice.Certificate (score)

variable {V E : Type} (g : Bridge.Graph V E) (A B : Finset V) (a b : V) {t : ℝ}

/-- The two stars have the same nonnegative strength. -/
def starGraph (ht : 0 ≤ t) : Bridge.Graph V (E ⊕ ↥A ⊕ ↥B) where
  left := Sum.elim g.left (Sum.elim Subtype.val Subtype.val)
  right := Sum.elim g.right (Sum.elim (fun _ => a) (fun _ => b))
  coupling := Sum.elim g.coupling (fun _ => t)
  nonneg := Sum.rec g.nonneg (fun _ => ht)

variable [Fintype V] [Fintype E]

/-- Normalized finite-star reading in the original angular law. -/
def ratio (t : ℝ) : ℝ :=
  (∫ z, XY.re (z a / z b) * (Lattice.Certificate.weight A a t z * Lattice.Certificate.weight B b t z)
    ∂Word.law g.charge g.coupling) /
  (∫ z, Lattice.Certificate.weight A a t z * Lattice.Certificate.weight B b t z ∂Word.law g.charge g.coupling)

omit [Fintype V] in
theorem star_weight (ht : 0 ≤ t) (z : V → Circle) :
    let G := starGraph g A B a b ht
    XY.angleWeight G.charge G.coupling 1 z =
      Lattice.Certificate.weight A a t z * Lattice.Certificate.weight B b t z *
        XY.angleWeight g.charge g.coupling 1 z := by
  intro G
  rw [XY.angleWeight, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change Real.exp ((∑ e, g.coupling e * XY.re (g.charge e z * 1)) +
    ((∑ x : ↥A, t * XY.re (z x.val / z a * 1)) +
     ∑ x : ↥B, t * XY.re (z x.val / z b * 1))) = _
  simp only [XY.angleWeight, Pi.one_apply, mul_one, Lattice.Certificate.weight, score, Finset.mul_sum,
    Real.exp_add]
  rw [mul_comm, Finset.sum_coe_sort A (fun x => t * XY.re (z x / z a)),
    Finset.sum_coe_sort B (fun x => t * XY.re (z x / z b))]

theorem ratio_eq (ht : 0 ≤ t) :
    let G := starGraph g A B a b ht
    ratio g A B a b t = XY.fourier G.charge G.coupling (XY.evaluation a / XY.evaluation b) := by
  dsimp only
  rw [ratio, Word.integral_law, Word.integral_law, XY.angleAverage, XY.angleAverage,
    div_div_div_cancel_right₀ (XY.partition_pos _ _ _).ne',
    XY.fourier, XY.coefficient, XY.partition]
  simp only [star_weight, mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

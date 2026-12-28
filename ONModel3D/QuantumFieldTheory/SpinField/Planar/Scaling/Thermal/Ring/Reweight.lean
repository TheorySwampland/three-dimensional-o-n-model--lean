module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Kernel

/-! The two-cut estimate after weakening. Condition on the spins in
the annulus using the actual bond coupling. Both critical spin laws
are then tested against the same conditional probability multiplied
by the local change of density. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Thermal.Ring (radius)
open Ring.Lattice (coupling shift)
open Bond (Sample)

namespace DoubleComparison

variable {B K n : ℕ} {p : Wall.Pair} {C D b d : ℝ} {v : Belt Sample B K}

/-- The same estimate applies to any event whose spin and bond
queries stay in the crossing annulus. -/
theorem event (h : DoubleComparison p B K n d C) (hg : Wall.Geometry p B K n)
    (hb : 0 ≤ b)
    (hz : (∫ σ, Real.exp (shift K (radius B K n) b σ)
      ∂(region (cutBox B K n) K (radius B K n) betaChi_pos.le).toMeasure) ≤
      D * ∫ σ, Real.exp (shift K (radius B K n) b σ) ∂(XY.freeState betaChi).toMeasure)
    {A : Set Sample} (ha : Bond.Local (annulus B K n) A)
    (E : Bool → Set Sample) (M : Bool × Bool → Set Sample) :
    ((p.trial B K d E M).tilt Prod.fst (law K (radius B K n) b)).real A ≤
      C * D * (doubleLaw B K n hb).toMeasure.real A := by
  let a := p.trial B K d E M
  let w (σ : SpinConfiguration 2) := a.wall false σ * a.wall true σ
  have hw : Measurable w :=
    (p.measurable (B := B) (K := K) (d := d) (E := E) (M := M) false).mul (p.measurable true)
  have hn (σ) : 0 ≤ w σ := mul_nonneg (a.nonneg _ _) (a.nonneg _ _)
  let J := coupling K (radius B K n) b
  unfold Trial.tilt law doubleLaw
  rw [Bond.weighted_probability J _ ha.measurable hw hn, Bond.event_probability J _ ha.measurable]
  exact h.heated hg hb hz (Bond.chance_measurable J ha.measurable) (ha.chance_depends J)
    (Bond.chance_nonneg J A) ⟨1, Bond.chance_le J A⟩

/-- An exact comparison with no additive error for the actual
two-colour success event. -/
theorem double (h : DoubleComparison p B K n d C) (hs : v.spin = Prod.fst)
    (hv : v.law n b = law K (radius B K n) b) (hg : Wall.Geometry p B K n)
    (hb : 0 ≤ b)
    (hz : (∫ σ, Real.exp (shift K (radius B K n) b σ)
      ∂(region (cutBox B K n) K (radius B K n) betaChi_pos.le).toMeasure) ≤
      D * ∫ σ, Real.exp (shift K (radius B K n) b σ) ∂(XY.freeState betaChi).toMeasure)
    (m : ℝ) :
    let a := (observe p B K n).trial v n m d
    (a.tilt v.spin (v.law n b)).real a.success ≤
      C * D * (doubleLaw B K n hb).toMeasure.real a.success := by
  intro a
  rw [hs, hv]
  exact h.event hg hb hz (success_local hs hg m d) _ _

/-- The form used in the double-cut field of the comparison certificate. -/
theorem cut_double (h : DoubleComparison p B K n d C) (hs : v.spin = Prod.fst)
    (hv : v.law n b = law K (radius B K n) b) (hg : Wall.Geometry p B K n)
    (hb : 0 ≤ b)
    (hz : (∫ σ, Real.exp (shift K (radius B K n) b σ)
      ∂(region (cutBox B K n) K (radius B K n) betaChi_pos.le).toMeasure) ≤
      D * ∫ σ, Real.exp (shift K (radius B K n) b σ) ∂(XY.freeState betaChi).toMeasure)
    {z : Cost} {δ : ℝ} (hcost : C * D ≤ z.double) (hδ : 0 ≤ δ) :
    let a := (observe p B K n).trial v n z.mass d
    (a.tilt v.spin (v.law n b)).real a.success ≤
      z.double * (doubleLaw B K n hb).toMeasure.real a.success + δ :=
  (h.double hs hv hg hb hz z.mass).trans <|
    (mul_le_mul_of_nonneg_right hcost measureReal_nonneg).trans (le_add_of_nonneg_right hδ)

end DoubleComparison

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ExteriorScore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Paired

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Closedness in mean of the exterior information in the
original field law. No completeness of the exterior sigma-algebra
is assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)

variable {V : Set (Point 2)}

theorem Seen.of_score (hy : Integrable y Q.toMeasure)
    (hs : ∀ ε > (0:ℝ), ∃ G : Decision (Exterior.Window V),
      (∫ ω, |y ω - exteriorTest G ω| ∂Q.toMeasure) < ε) :
    Seen Q V y := by
  let μ := Q.toMeasure
  let Y := μ[y | Exterior.information V]
  have hi : Integrable Y μ := integrable_condExp
  have hm : Measurable[Exterior.information V] Y := stronglyMeasurable_condExp.measurable
  have hz : (∫ ω, |Y ω - y ω| ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => abs_nonneg _)
    by_contra! hp
    obtain ⟨G,hg⟩ := hs _ (half_pos hp)
    let Z := exteriorTest G
    have he : Measurable[Exterior.information V] Z := G.measurable.comp (comap_measurable (Exterior.record V))
    have ht : Integrable Z μ := Z.integrable μ
    have hu := condExp_sub (μ := μ) hy ht (Exterior.information V)
    rw [condExp_of_stronglyMeasurable (Exterior.information_le _) he.stronglyMeasurable ht] at hu
    have hb : (∫ ω, |Y ω - Z ω| ∂μ) ≤ ∫ ω, |y ω - Z ω| ∂μ :=
      (integral_congr_ae (hu.symm.fun_comp abs)).trans_le
        (integral_abs_condExp_le (m := Exterior.information V) (μ := μ) (y-⇑Z))
    have hw := integral_mono (hi.sub hy).abs ((hi.sub' ht).abs.add (ht.sub' hy).abs)
      (fun ω => abs_sub_le _ (Z ω) _)
    rw [integral_add' (hi.sub' ht).abs (ht.sub' hy).abs] at hw
    simp_rw [abs_sub_comm (Z _) (y _)] at hw
    exact hw.not_gt ((add_lt_add (hb.trans_lt hg) hg).trans_eq (add_halves _))
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (hi.sub' hy).abs).mp hz
  exact ⟨Y,hm,ha.mono fun ω hω => sub_eq_zero.mp (abs_eq_zero.mp hω)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

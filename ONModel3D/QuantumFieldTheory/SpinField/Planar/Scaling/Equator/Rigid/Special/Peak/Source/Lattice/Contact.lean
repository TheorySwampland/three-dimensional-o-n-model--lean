module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Only the two coefficients of the subtracted distribution are
needed in the cap limit. On any prescribed separation the smaller
cutoff is identically one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Diagonal (Kernel Representation)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos
open Insertion (loss loss_one regularPart)

variable {P : LengthPair} {d T ε C : ℝ} {K : Kernel} {m : Point 2 → ℝ} {F : PairField}

theorem contact (r : Representation F d T ε C K m) {z : Point 2} (hz : 2*ε ≤ chord 0 z)
    {b : Point 2 → ℝ} (hb : SmoothTest b) (h₀ : b 0 = 0)
    (hi : Integrable (Cap.oscillation z b) Cap.area) :
    |Cap.slope F d T z b| ≤ density 3 z * (C * loss ε * Cap.cost z b) := by
  have hε := r.positive
  have hz' := (le_div_iff₀ hε).mpr hz
  have he : Cap.outside ε z = 1 := smoothTransition.one_of_one_le
    (show 1 ≤ chord 0 z / ε - 1 by linarith only [hz'])
  have h₁ : |b z * m z| ≤ density 3 z * C * loss ε * |b z| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((r.mass z).trans (le_mul_of_one_le_right
        (mul_nonneg (density_pos _ _).le r.cost) (loss_one hε))) (abs_nonneg _)
  have h₂ : |∫ q, regularPart ε b z (K z) q| ≤
      density 3 z * C * loss ε * ∫ q, Cap.oscillation z b q ∂Cap.area := by
    rw [← Real.norm_eq_abs, Cap.integral_area, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((Cap.integrable_area.mp hi).const_mul _) ?_
    filter_upwards [r.residual_ae z] with q hq
    rw [Real.norm_eq_abs]
    exact (hq b).trans_eq (by ring)
  have hv := r.response z b hb h₀
  rw [he, one_mul] at hv
  rw [hv]
  exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by unfold Cap.cost; ring)

def Represented (F : PairField) (d : ℝ) : Prop :=
  ∀ T > 0, ∀ ε > 0, ∃ (K : Kernel) (m : Point 2 → ℝ) (C : ℝ), Representation F d T ε C K m

theorem Represented.variation (h : Represented (unitField P d) d) (hd : d ≠ 0)
    (hp : DifferentiablePair P)
    (hm : ∀ T > 0, ∀ ρ > 0, ∀ n t : ℝ,
      Measurable (fun z => Cap.profile (unitField P d) d T z (Cap.localized n ρ z) t)) :
    Cap.Variation (unitField P d) d := by
  refine ⟨fun _ hT _ hρ n _ hz => hp.surface hd hT hρ n hz, hm, ?_⟩
  intro T hT ε hε
  obtain ⟨K, m, C, r⟩ := h T hT _ (half_pos hε)
  refine ⟨C * loss (ε / 2), mul_nonneg r.cost (zero_le_one.trans (loss_one (half_pos hε))), ?_⟩
  intro z hz b hb hB h₀ hi
  exact contact r (by linarith only [hz]) ⟨hb, hB⟩ h₀ hi


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end

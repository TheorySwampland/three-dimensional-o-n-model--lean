module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch

/-! Opposite signs force separate clusters in each colour. The resulting
unsigned crossing table has a continuous probability on each spin sample,
so its cost can be localized to a fourfold punctured cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Collision (State)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate.Angle (wall_nonempty)
open Stress.Fixed.Construction.ContactGrid (aligned_exterior)
open Stress.Fixed.Gap.Arm (Bad BondState window collar_family)
open Exclusion.Delete.Bond (ae_sign restrict Sample label_eq signed_along local_restrict cylinder)
open Exclusion.Delete.Single (likelihood likelihood_nonneg likelihood_depends continuous_likelihood)
open Delete (Collar punctured)
open scoped Classical

variable {β C : ℝ} {t r R n : ℕ} {A : Finset Site}

def probability (β : ℝ) (ν : State) (w : BondState A) : ℝ :=
  ∫ σ, likelihood (fun _ => β) w σ ∂ν.toMeasure

def unsigned (β : ℝ) (ν : State) (r R : ℕ) : ℝ :=
  ∑ w : BondState (annulus r R) with Bad (r+1) R w, probability β ν w

def failure (β : ℝ) (t r R : ℕ) : ℝ :=
  unsigned β (punctured β t (4*R)) r R

theorem probability_nonneg (hβ : 0 ≤ β) (ν : State) (w : BondState A) :
    0 ≤ probability β ν w :=
  integral_nonneg (likelihood_nonneg (fun _ => hβ) w)

theorem failure_nonneg (hβ : 0 ≤ β) (t r R : ℕ) : 0 ≤ failure β t r R :=
  Finset.sum_nonneg fun _ _ => probability_nonneg hβ _ _

theorem probability_eq (hβ : 0 ≤ β) (ν : State) (w : BondState A) :
    (Exclusion.Delete.Bond.law (fun _ => β) ν).toMeasure.real (restrict A ⁻¹' {w}) = probability β ν w := by
  rw [Exclusion.Delete.Bond.event_probability _ _ (local_restrict {w}).measurable]
  exact integral_congr_ae (.of_forall fun σ => cylinder (J := fun _ => β) (fun _ => hβ) σ w)

theorem unsigned_eq (hβ : 0 ≤ β) (ν : State) (r R : ℕ) :
    (Exclusion.Delete.Bond.law (fun _ => β) ν).toMeasure.real
      (restrict (annulus r R) ⁻¹' {w | Bad (r+1) R w}) = unsigned β ν r R := by
  let A := annulus r R
  let S := Finset.univ.filter (Bad (A := A) (r+1) R)
  have he : restrict A ⁻¹' {w | Bad (r+1) R w} =
      ⋃ w ∈ S, restrict A ⁻¹' {w} := by
    ext ω
    simp [S]
  have hd : Set.PairwiseDisjoint ↑S (fun w => restrict A ⁻¹' {w}) := by
    intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun z hx hy => hxy
      ((show restrict A z = x from hx).symm.trans (show restrict A z = y from hy))
  rw [he, measureReal_biUnion_finset hd (fun w _ => (local_restrict {w}).measurable)]
  exact Finset.sum_congr rfl fun w _ => probability_eq hβ ν w

theorem bad {ω : Sample} (hs : ∀ i e, ω.2 i e = true →
    0 < (ω.1 e.1).val i * (ω.1 (target e)).val i)
    (h : ω ∈ four A (cubeWall (r+1)) (cubeWall R)) : Bad (r+1) R (restrict A ω) := by
  intro i
  obtain ⟨x, hx, hx', u, hu, hxu⟩ := mem_four.mp h (i,true)
  obtain ⟨y, hy, hy', v, hv, hyv⟩ := mem_four.mp h (i,false)
  refine ⟨x, hx, y, hy, ?_, ⟨u, hu, label_eq.mp hxu⟩, v, hv, label_eq.mp hyv⟩
  intro he
  have hp := (signed_along (k := (i,true)) hs (label_eq.mpr he)).mp hx'
  exact (show (ω.1 y).val i < 0 from hy').not_gt hp

theorem cost_unsigned (hβ : 0 ≤ β) (t n r R : ℕ) :
    cost β t n r R ≤ unsigned β (punctured β t n) r R := by
  rw [← unsigned_eq hβ]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_sign (fun _ => β) (punctured β t n)] with ω hs
  exact bad hs

theorem localize (hβ : 0 ≤ β) (hC : 0 < C) (h : Collar β t R C)
    (hr : 4*t ≤ r) (hR : r < R) (hn : 4*R ≤ n) :
    cost β t n r R ≤ C * failure β t r R := by
  refine (cost_unsigned hβ t n r R).trans ?_
  rw [failure, unsigned, unsigned, Finset.mul_sum]
  have hh := (wall_nonempty (by omega : 1 ≤ R)).mono (rim hR le_rfl)
  have hu : annulus r R ⊆ window t R := sub hr le_rfl
  let o : ↥(window t n) := ⟨hh.choose, (sub hr (by omega : R ≤ n)) hh.choose_spec⟩
  refine Finset.sum_le_sum fun w _ => ?_
  have he := (collar_family (by omega : 4*t < R) hn).estimate hβ o
    (C := fun _ => C) (F := fun _ => likelihood (fun _ => β) w) (fun _ => hC) (fun _ => h)
    (fun _ => continuous_likelihood _ _) (fun _ => likelihood_nonneg (fun _ => hβ) w)
    (fun _ => (likelihood_depends _ w).mono (Finset.coe_subset.mpr hu))
  simp only [Fintype.prod_unique] at he
  simp only [probability, punctured, XY.freeLaw, aligned_exterior]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire
end

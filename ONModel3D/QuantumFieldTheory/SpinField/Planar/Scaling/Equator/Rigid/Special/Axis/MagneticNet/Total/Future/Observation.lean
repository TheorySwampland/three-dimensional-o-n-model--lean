module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
import Mathlib.Tactic.Ring

/-! Scalar powers of local tests detect all square-integrable real observations of a field record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory QFTInfra.Foundation
open FirstZero (RegularLaw)
open Recovery.Strong
open Recovery.Strong.Magnetic (Window info record)
open Stress.Shear.Net
open scoped Topology

private theorem window_sum {U : Set (Point 2)} {J : Type}
    (f : J → Window U) (a : J → ℝ) (s : Finset J) :
    HasCompactSupport ⇑(∑ i ∈ s, a i • (f i).val) ∧
      tsupport ⇑(∑ i ∈ s, a i • (f i).val) ⊆ U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨HasCompactSupport.zero, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨((f i).property.1.smul_left (f := fun _ => a i)).add ih.1, ?_⟩
    intro x hx
    rcases tsupport_add ⇑(a i • (f i).val) ⇑(∑ j ∈ s, a j • (f j).val) hx with hx | hx
    · exact (f i).property.2 (tsupport_smul_subset_right (fun _ => a i) ⇑(f i).val hx)
    · exact ih.2 hx

private theorem record_projection {U : Set (Point 2)} {J : Type} [Fintype J]
    (f : J → Window U) (L : StrongDual ℝ (J → ℝ)) :
    ∃ g : Window U, ∀ ω : Field 2, L (fun i => ω (f i).val) = ω g.val := by
  classical
  refine ⟨⟨_,window_sum f (fun i => L (Pi.single i 1)) Finset.univ⟩, fun ω => ?_⟩
  rw [← L.sum_comp_single,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change L (Pi.single i (ω (f i).val)) = ω (L (Pi.single i 1) • (f i).val)
  have he : Pi.single i (ω (f i).val) = ω (f i).val • (Pi.single i 1 : J → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

variable {Q : FieldLaw 2} {U : Set (Point 2)} {v : Field 2 → ℝ}

private theorem cylinder_orthogonal (hm : RegularLaw Q) (hv : MemLp v 2 Q.toMeasure)
    (hmeas : Measurable v)
    (hz : ∀ (g : Window U) (n : ℕ), (∫ ω, v ω * (ω g.val) ^ n ∂Q.toMeasure) = 0)
    {Y : Field 2 → ℝ} (hY : Exterior.Cylinder U Y) :
    (∫ ω, v ω * Y ω ∂Q.toMeasure) = 0 := by
  have hmem := hY.memLp Q.toMeasure
  obtain ⟨s,P,rfl⟩ := hY
  let X (ω : Field 2) (i : ↥s) := ω i.val.val
  have hX : Measurable X := Measurable.of_eval fun i => (continuous_eval_const i.val.val).measurable
  change (∫ ω, v ω * P (X ω) ∂Q.toMeasure) = 0
  refine Law.integral_mul_eq_zero hmeas hv hX ?_ ?_ ?_ P.continuous.measurable hmem
  · intro L
    obtain ⟨g,hg⟩ := record_projection (fun i : ↥s => i.val) L
    change MemLp (fun ω => Real.exp |L (fun i : ↥s => ω i.val.val)|) 2 Q.toMeasure
    simp_rw [hg]
    exact Law.memLp_exp hm g.property.1
  · intro L n
    obtain ⟨g,hg⟩ := record_projection (fun i : ↥s => i.val) L
    change MemLp (fun ω => L (fun i : ↥s => ω i.val.val) ^ n) 2 Q.toMeasure
    simp_rw [hg]
    exact Law.memLp_power hm.products g.val n
  · intro L n
    obtain ⟨g,hg⟩ := record_projection (fun i : ↥s => i.val) L
    change (∫ ω, v ω * L (fun i : ↥s => ω i.val.val) ^ n ∂Q.toMeasure) = 0
    simp_rw [hg]
    exact hz g n

theorem real_record_eq_zero (hm : RegularLaw Q) (hv : MemLp v 2 Q.toMeasure)
    (hmeas : Measurable v) (hinfo : AEStronglyMeasurable[info U] v Q.toMeasure)
    (hz : ∀ (g : Window U) (n : ℕ), (∫ ω, v ω * (ω g.val) ^ n ∂Q.toMeasure) = 0) :
    v =ᵐ[Q.toMeasure] (0 : Field 2 → ℝ) := by
  have hvv := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hnonneg : 0 ≤ ∫ ω, (v ω)^2 ∂Q.toMeasure := integral_nonneg fun _ => sq_nonneg _
  have hle : (∫ ω, (v ω)^2 ∂Q.toMeasure) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨Y,hY,hclose⟩ := Recovery.Plane.dense hinfo hv hε
    have hy := hY.memLp Q.toMeasure
    have hyy := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy
    have hvy : Integrable (fun ω => v ω * Y ω) Q.toMeasure := hv.integrable_mul hy
    have hs : Integrable (fun ω => (v ω)^2 - 2 * (v ω * Y ω)) Q.toMeasure :=
      hvv.sub (hvy.const_mul 2)
    have hpair := cylinder_orthogonal hm hv hmeas hz hY
    have hcalc : (∫ ω, (v ω - Y ω)^2 ∂Q.toMeasure) =
        (∫ ω, (v ω)^2 ∂Q.toMeasure) + (∫ ω, (Y ω)^2 ∂Q.toMeasure) := by
      calc
        _ = ∫ ω, ((v ω)^2 - 2 * (v ω * Y ω)) + (Y ω)^2 ∂Q.toMeasure := by
          apply integral_congr_ae
          exact .of_forall fun _ => by ring
        _ = _ := by
          rw [integral_add hs hyy,
            integral_sub hvv (hvy.const_mul 2), integral_const_mul, hpair, mul_zero, sub_zero]
    rw [hcalc] at hclose
    simpa only [zero_add] using
      ((le_add_of_nonneg_right (integral_nonneg fun ω => sq_nonneg (Y ω))).trans_lt hclose).le
  have he := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (v ω)) hvv).mp
    (le_antisymm hle hnonneg)
  filter_upwards [he] with ω hω
  exact sq_eq_zero_iff.mp hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end

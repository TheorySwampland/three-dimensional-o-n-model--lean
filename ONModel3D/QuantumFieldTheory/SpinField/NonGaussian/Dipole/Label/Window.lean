module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Split
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Leg.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Fusion.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Scale
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Swap

/-! A double insertion and two averaged legs. If the centers are
close we enlarge both windows and use the same one-visit estimate
as for the encounter count. Otherwise we use the fixed-leg estimate
before integrating the second leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Encounter (rawFusion point_fusion_nonneg)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}

theorem enlarged_variance (hν : IsFreeBoundaryState β ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 0 < s → ∀ r : ℕ, r ≤ 7*s →
      Charge.variance ν r ≤ K * (box s).card * boxSum ν s := by
  obtain ⟨A,hA,ha⟩ := variance_seven hν
  obtain ⟨B,hB,hb⟩ := Charge.Lower.variance_upper hν
  refine ⟨A*B,by positivity,fun s hs r hr => ?_⟩
  refine ((variance_mono hν hr).trans (ha s hs s le_rfl)).trans ?_
  exact (mul_le_mul_of_nonneg_left (hb s hs) hA.le).trans_eq (by ring)

theorem triple_fusion (hν : IsFreeBoundaryState β ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 0 < s →
      rawFusion ν (3*s) 0 ≤ K * (box s).card * boxSum ν s * Real.sqrt (harmonic ν s) := by
  obtain ⟨B,hB,hb⟩ := enlarged_variance hν
  obtain ⟨A,hA,ha⟩ := Encounter.fusion_sq_le hν
  let D := 1 + 125 * ((3 : ℕ):ℝ)^3
  have hd : 0 < D := by unfold D; positivity
  refine ⟨B * Real.sqrt (A*D),by positivity,fun s hs => ?_⟩
  have h0 : (0:Site) ∈ box (3*s) := by rw [Critical.mem_box_norm,norm_zero]; positivity
  have hv := Charge.variance_pos hν (3*s)
  have hc := Charge.mass_upper_of_scale hν (L := 3) (by decide)
    (r := s) (R := 3*s) (by omega) le_rfl
  have hu : harmonic ν (3*s) ≤ D * harmonic ν s := by
    rw [harmonic, harmonic, ← mul_div_assoc]
    refine (div_le_div_of_nonneg_right hc (volume_pos _).le).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg hd.le (Charge.mass_pos hν _).le) (volume_pos _)
      (Nat.cast_le.mpr (Finset.card_le_card (Critical.Cut.box_subset (by omega))))
  have hm := harmonic_pos hν s
  have hf : Charge.fusion ν (3*s) 0 ≤ Real.sqrt (A*D) * Real.sqrt (harmonic ν s) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hm.le,mul_assoc]
    exact (ha _ (by omega) _ h0).trans (mul_le_mul_of_nonneg_left hu hA.le)
  rw [Encounter.fusion_eq_div hν] at hf
  refine ((div_le_iff₀ hv).mp hf).trans ?_
  exact (mul_le_mul_of_nonneg_left (hb s hs (3*s) (by omega)) (show 0 ≤
    Real.sqrt (A*D) * Real.sqrt (harmonic ν s) by positivity)).trans_eq (by ring)

private theorem close_sum (hν : IsFreeBoundaryState β ν) {x p : Site}
    (hp : dist x p ≤ ((2*s : ℕ):ℝ)) :
    (∑ v ∈ box s, ∑ u ∈ box s, Bridge.fourPoint ν x x (p+v) (x+u)) ≤
      rawFusion ν (3*s) 0 := by
  let f := fun v : Site => p+v-x
  have hi : Function.Injective f := fun _ _ h => add_left_cancel (sub_left_injective h)
  have hs (v : Site) (hv : v ∈ box s) : f v ∈ box (3*s) := by
    rw [Critical.mem_box_norm]
    unfold f
    rw [← dist_eq_norm]
    refine (dist_triangle _ p _).trans ?_
    rw [dist_self_add_left,dist_comm p x]
    refine (add_le_add (Critical.mem_box_norm.mp hv) hp).trans ?_
    push_cast
    linarith
  have he (v u : Site) :
      Bridge.fourPoint ν x x (p+v) (x+u) = Bridge.fourPoint ν (f v) u 0 0 := by
    rw [free_unique hν Threshold.free_boundary,Residence.fourPoint_center,
      add_sub_cancel_left,Bridge.fourPoint_swap]
  simp_rw [he]
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Critical.Cut.box_subset (show s ≤ 3*s by omega)) (f := fun u => Bridge.fourPoint ν (f v) u 0 0)
      (fun _ _ _ => point_fusion_nonneg hν _ _ _)).trans ?_
  exact Macro.sum_reindex_le (f := fun a => ∑ c ∈ box (3*s), Bridge.fourPoint ν a c 0 0)
    (fun _ => Finset.sum_nonneg fun _ _ => point_fusion_nonneg hν _ _ _) hi hs

theorem two_averages (hν : IsFreeBoundaryState β ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 0 < s → ∀ x p : Site,
      (∑ v ∈ box s, ∑ u ∈ box s, Bridge.fourPoint ν x x (p+v) (x+u)) ≤
        K * (box s).card * boxSum ν s * Real.sqrt (harmonic ν s) := by
  obtain ⟨A,hA,ha⟩ := triple_fusion hν
  obtain ⟨B,hB,hb⟩ := shifted_leg hν 1
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),fun s hs x p => ?_⟩
  have hx := Threshold.boxSum_pos hν s
  rcases le_total (dist x p) ((2*s : ℕ):ℝ) with h|h
  · refine ((close_sum hν h).trans (ha s hs)).trans ?_
    gcongr
    exact le_max_left _ _
  · have hl (v : Site) (hv : v ∈ box s) : (s:ℝ) ≤ 1 * dist x (p+v) := by
      have hh := Far.shift (L := 1) (x := p) (y := x) (s := s)
        (by unfold Far; rw [dist_comm]; exact h) hv
      rwa [one_mul, dist_comm, ← show ((1*s:ℕ):ℝ) = s by rw [one_mul]]
    refine (Finset.sum_le_card_nsmul (box s) _ _ (fun v hv =>
      hb s hs x (p+v) x (by simpa only [Nat.cast_one] using hl v hv))).trans ?_
    rw [nsmul_eq_mul]
    calc
      _ = B * (box s).card * boxSum ν s * Real.sqrt (harmonic ν s) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

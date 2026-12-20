module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Readout
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Test
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! The aligned density of angles and its one-site log oscillation in
chord distance, os/vector/patch.md, line 56. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record)
open Amplitude (alignedExterior inside circleZ circleZ_pos)
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {i j : Fin N} (hij : i ≠ j) (β : ℝ) (D : Finset Site)

def angularDensity (U : Record i j) : C(↥D → Circle, ℝ) :=
  ⟨fun z => weight β D (fun x => (alignedExterior hij U x).val)
    (Charge.joined (↥D) hij (inside D U, z)) / circleZ hij β (alignedExterior hij U) (inside D U),
    (Amplitude.continuous_circleWeight hij β (alignedExterior hij U) (inside D U)).div_const _⟩

theorem angularDensity_pos (U : Record i j) (z : ↥D → Circle) : 0 < angularDensity hij β D U z :=
  div_pos (Real.exp_pos _) (circleZ_pos _ _ _ _)

private theorem continuous_angleWeight :
    Continuous (fun p : Record i j × (↥D → Circle) =>
      weight β D (fun x => (alignedExterior hij p.1 x).val)
        (Charge.joined (↥D) hij (inside D p.1, p.2))) := by
  refine continuous_weight_param (Λ := D) (continuous_const (y := β)) ?_ ?_
  · apply continuous_pi
    intro x
    exact continuous_subtypeVal.comp ((continuous_apply x).comp
      ((Amplitude.continuous_alignedExterior hij).comp continuous_fst))
  · exact (Charge.continuous_joined (↥D) hij).comp
      (((Amplitude.continuous_inside i j D).comp continuous_fst).prodMk continuous_snd)

private theorem continuous_angleZ :
    Continuous (fun U => circleZ hij β (alignedExterior hij U) (inside D U)) := by
  simpa only [Measure.restrict_univ, circleZ] using
    continuous_parametric_integral_of_continuous (μ := XY.product (↥D))
      (f := fun U z => weight β D (fun x => (alignedExterior hij U x).val)
        (Charge.joined (↥D) hij (inside D U, z))) (continuous_angleWeight hij β D) isCompact_univ

theorem continuous_angularDensity_apply :
    Continuous (fun p : Record i j × (↥D → Circle) => angularDensity hij β D p.1 p.2) := by
  simp only [angularDensity, ContinuousMap.coe_mk]
  refine (continuous_angleWeight hij β D).div ?_ ?_
  · exact (continuous_angleZ hij β D).comp continuous_fst
  · exact fun p => (circleZ_pos hij β (alignedExterior hij p.1) (inside D p.1)).ne'

theorem continuous_angularDensity : Continuous (angularDensity hij β D) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_angularDensity_apply hij β D)

theorem integral_angularDensity (U : Record i j) (F : C(↥D → Circle, ℝ)) :
    (∫ z, F z * angularDensity hij β D U z ∂XY.product (↥D)) =
      alignedMean β D (Amplitude.length U) F := by
  rw [alignedMean_eq hij]
  simp only [angularDensity, ContinuousMap.coe_mk, ← mul_div_assoc, integral_div]

private theorem inner_chord (u : Charge.Disc i j) (z w : Circle) (s : Spin N) :
    |⟪(Charge.joinSpin hij (u, z)).val, s.val⟫_ℝ -
      ⟪(Charge.joinSpin hij (u, w)).val, s.val⟫_ℝ| ≤ dist z w := by
  have hs : ‖Charge.coord i j s‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Charge.norm_coord_sq hij, one_pow]
    exact sub_le_self _ (sq_nonneg _)
  have hu : Charge.discRadius u ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  rw [Charge.inner_split hij, Charge.inner_split hij, Charge.spinProj_joinSpin,
    Charge.spinProj_joinSpin, Charge.coord_joinSpin, Charge.coord_joinSpin, add_sub_add_left_eq_sub,
    ← Complex.sub_re, ← sub_mul, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Charge.discRadius_nonneg _)]
  change _ ≤ dist (z : ℂ) (w : ℂ)
  rw [dist_eq_norm]
  exact (mul_le_of_le_one_right (mul_nonneg (Charge.discRadius_nonneg _) (norm_nonneg _)) hs).trans
    (mul_le_of_le_one_left (norm_nonneg _) hu)

theorem abs_log_angularDensity_sub (U : Record i j) (x : ↥D) (z w : ↥D → Circle)
    (he : ∀ y, y ≠ x → z y = w y) :
    |Real.log (angularDensity hij β D U z) - Real.log (angularDensity hij β D U w)| ≤
      6 * |β| * dist (z x) (w x) := by
  let S := incidentBonds D ∩ incidentBonds {x.val}
  let σ (t : ↥D → Circle) :=
    fillRegion D (alignedExterior hij U) (Charge.joined (↥D) hij (inside D U, t))
  let E (t : ↥D → Circle) (e : Site × Fin 3) := ⟪(σ t e.1).val, (σ t (target e)).val⟫_ℝ
  have hfix (y : Site) (hy : y ≠ x.val) : σ z y = σ w y := by
    by_cases h : y ∈ D
    · simp only [σ, fillRegion, dite_eq_left h, Charge.joined,
        he ⟨y, h⟩ (fun e => hy (congrArg Subtype.val e))]
    · simp only [σ, fillRegion, dite_eq_right h]
  have hx (t) : σ t x.val = Charge.joinSpin hij (U x.val, t x) := by
    simp only [σ, fillRegion, dite_eq_left x.property, Charge.joined, inside]
  have hsum : ∑ e ∈ S, (E z e - E w e) = ∑ e ∈ incidentBonds D, (E z e - E w e) := by
    refine Finset.sum_subset (show S ⊆ incidentBonds D from Finset.inter_subset_left) ?_
    intro e he' hn
    have h : e ∉ incidentBonds {x.val} := fun h => hn (Finset.mem_inter.mpr ⟨he', h⟩)
    simp only [mem_incident, Finset.mem_singleton, not_or] at h
    simp only [E, hfix _ h.1, hfix _ h.2, sub_self]
  have hb (e : Site × Fin 3) (he' : e ∈ S) : |E z e - E w e| ≤ dist (z x) (w x) := by
    have hne : target e ≠ e.1 := by
      intro h
      have hh := congrFun h e.2
      simp [target] at hh
    have h := (Finset.mem_inter.mp he').2
    simp only [mem_incident, Finset.mem_singleton] at h
    unfold E
    rcases h with h | h
    · rw [h, hfix _ (hne.trans_eq h), hx, hx]
      exact inner_chord hij (U x.val) (z x) (w x) (σ w (target e))
    · rw [h, hfix _ (hne.symm.trans_eq h), hx, hx, ← real_inner_comm (σ w e.1).val,
        ← real_inner_comm (σ w e.1).val]
      exact inner_chord hij (U x.val) (z x) (w x) (σ w e.1)
  have hc : (S.card : ℝ) ≤ 6 := by
    exact_mod_cast (Finset.card_le_card
      (show S ⊆ incidentBonds {x.val} from Finset.inter_subset_right)).trans
      (incident_singleton_card x.val)
  have hlog (t : ↥D → Circle) : Real.log (angularDensity hij β D U t) =
      β * (∑ e ∈ incidentBonds D, E t e) - Real.log (circleZ hij β (alignedExterior hij U)
        (inside D U)) := by
    simp only [angularDensity, ContinuousMap.coe_mk, weight_fill, Real.log_div (Real.exp_pos _).ne'
      (circleZ_pos _ _ _ _).ne', Real.log_exp]
    rfl
  rw [hlog, hlog, sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib, ← hsum,
    abs_mul, mul_comm 6, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc dist_nonneg

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end

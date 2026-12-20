module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Uniform

/-! Selection of the supporting face by vanishing fields on even tori,
as in continuity/face.md and continuity/transverse.md. Taking the empty
family of windows in the comparison of continuity/resample.md (3)
bounds the mean field contribution from below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation

variable {N : ℕ+} {β : ℝ} {e : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem IsMaximal.le_errorTerm (hm : IsMaximal β e μ)
    {T : Type} [AddCommGroup T] [Fintype T] {q : Site →+ T} {h : ℝ}
    (r : ℕ) (hi : Set.InjOn q (neighborhood (box (r+1)) : Set Site)) (hh : 0 < h) :
    h * (box (r+1)).card * spontaneousMagnetization N β ≤ errorTerm β q e h r := by
  let Λ := box (r+1)
  have hb (σ : SpinConfiguration N) :
      h * resample β Λ (patch e Λ) σ ≤ errorTerm β q e h r := by
    have hu := uniform_gap (β := β) (C := 0) e r hi ∅ (Fin.elim0 : Fin 0 → Slot e e)
      (fun _ => Fin.elim0) (by simp) hh zero_lt_one σ (by simp [batch])
    simpa only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul,
      zero_add,add_zero] using hu
  have hc := (continuous_resample β Λ (patch e Λ)).const_mul h
  have he := integral_mono (μ := μ.toMeasure)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _) hb
  rw [integral_const_mul,integral_patch e Λ hm.coordinate hm.stationary hm.gibbs,
    integral_const,probReal_univ,one_smul,← mul_assoc] at he
  exact he

theorem IsMaximal.selection_bound (hm : IsMaximal β e μ) {m : ℕ} (hmpos : 0 < m) :
    spontaneousMagnetization N β - magnetization (fieldState β (quotient (m^2)) e (1/m)) e ≤
      ((248 * |β| + 2) * 700) * (1/(m:ℝ)) := by
  let n := m^2
  let V : ℝ := Fintype.card (Cell n)
  let h := 1/(m:ℝ)
  let z := spontaneousMagnetization N β
  let M := magnetization (fieldState β (quotient n) e h) e
  have hh : 0 < h := by unfold h; positivity
  have hle : h ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ m from hmpos))
  have hn : 1 ≤ n := pow_pos hmpos 2
  have hv : 0 < V := by unfold V; rw [cell_card]; positivity
  have hcard : ((box n).card : ℝ) ≤ V := by
    have hcard' := ((box n).image (quotient n)).card_le_univ
    rw [Finset.card_image_of_injOn (quotient_windows n)] at hcard'
    exact Nat.cast_le.mpr hcard'
  have hw : 700 * (n:ℝ)^2 ≤ 700 * (h^2 * V) :=
    mul_le_mul_of_nonneg_left ((window_volume_lower hmpos).trans
      (mul_le_mul_of_nonneg_left hcard (sq_nonneg _))) (by norm_num)
  have hs := mul_le_mul_of_nonneg_left ((surface_le hn).trans hw)
    (by positivity : (0 : ℝ) ≤ 248 * |β|)
  have hc : h * (V - (box (2*n+1)).card) ≤ 700 * (h^2 * V) :=
    (mul_le_mul_of_nonneg_left ((complement_le hn).trans hw) hh.le).trans
      (mul_le_of_le_one_left (by positivity) hle)
  have hz : z ∈ Set.Icc (0:ℝ) 1 := spontaneousMagnetization_mem_Icc N β
  have hd := (mul_le_mul_of_nonneg_right hc hz.1).trans
    (mul_le_of_le_one_right (by positivity) hz.2)
  have he : h * (box (2*n+1)).card * z ≤
      248 * |β| * ((box (2*n+1) \ box (2*n)).card : ℝ) +
        h * (V - (box (2*n+1)).card) + h * (V * M) :=
    hm.le_errorTerm (2*n) (quotient_neighborhood n) hh
  change z - M ≤ ((248 * |β| + 2) * 700) * h
  apply le_of_mul_le_mul_left _ (mul_pos hh hv)
  linarith only [he,hs,hc,hd]

theorem IsMaximal.tendsto_field_coordinate (hm : IsMaximal β e μ) :
    Tendsto (fun m : ℕ => magnetization (fieldState β (quotient (m^2)) e (1/m)) e)
      atTop (𝓝 (spontaneousMagnetization N β)) := by
  have hh : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hl := (hh.const_mul ((248 * |β| + 2) * 700)).const_sub (spontaneousMagnetization N β)
  have hu := (tendsto_field_excess β e).add_const (spontaneousMagnetization N β)
  rw [mul_zero,sub_zero] at hl
  rw [zero_add] at hu
  refine hl.squeeze' hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hmpos
    exact sub_le_comm.mp (hm.selection_bound hmpos)
  · filter_upwards with m
    let M := magnetization (fieldState β (quotient (m^2)) e (1/m))
    have hM : M e ≤ ‖M‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le M e))
    exact hM.trans (sub_le_iff_le_add.mp (le_max_left _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The supporting-face cost in continuity/resample.md (3) and
os/vector/activate.md (7). We retain the field contribution subtracted
by the mean on the face in the estimate of Critical.Activation.Stability.
Only the excess over the thermodynamic maximum needs to tend to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open MeasureTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

variable {N : ℕ+}

/-- Every accumulation point is a stationary Gibbs state, hence has
magnetization norm at most the spontaneous magnetization. -/
theorem tendsto_field_excess (β : ℝ) (e : Fin N) :
    Tendsto (fun m : ℕ => max (‖magnetization (fieldState β (quotient (m^2)) e (1/m))‖ -
      spontaneousMagnetization N β) 0) atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hh : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u := fun m : ℕ => fieldState β (quotient (m^2)) e (1/m)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨ht,hg⟩ := gibbs_of_field_tendsto (T := fun m => Cell (m^2))
    (p := fun m => quotient (m^2)) (hh.mono_left hU)
    (fun S => (hs.eventually (quotient_eventual S)).filter_mono hU) hu
  have hc : Continuous (fun μ : ProbabilityMeasure (SpinConfiguration N) =>
      max (‖magnetization μ‖ - spontaneousMagnetization N β) 0) :=
    ((continuous_magnetization N).norm.sub continuous_const).max continuous_const
  have hv := (hc.tendsto _).comp hu
  rw [max_eq_right (sub_nonpos.mpr (norm_magnetization_le ht hg))] at hv
  exact hv

/-- The missing sites contribute at most one additional copy of the
complement cost when the supporting magnetization is subtracted. -/
theorem errorTerm_sub_upper (β : ℝ) (e : Fin N) {m : ℕ} (hm : 0 < m) :
    errorTerm β (quotient (m^2)) e (1/m) (2*m^2) -
      1/(m:ℝ) * (box (2*m^2+1)).card * spontaneousMagnetization N β ≤
      ((248 * |β| + 2) * 700 * (1/(m:ℝ)) +
        216 * max (‖magnetization (fieldState β (quotient (m^2)) e (1/m))‖ -
          spontaneousMagnetization N β) 0) * (1/(m:ℝ)) * (box (m^2)).card := by
  let n := m^2
  let V : ℝ := (box n).card
  let h := 1/(m:ℝ)
  let M := magnetization (fieldState β (quotient n) e h)
  let z := spontaneousMagnetization N β
  let a := max (‖M‖ - z) 0
  have hh : 0 < h := by unfold h; positivity
  have hle : h ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ m from hm))
  have hn : 1 ≤ n := pow_pos hm 2
  have hw : 700 * (n:ℝ)^2 ≤ 700 * (h^2 * V) :=
    mul_le_mul_of_nonneg_left (window_volume_lower hm) (by norm_num)
  have hs := mul_le_mul_of_nonneg_left ((surface_le hn).trans hw)
    (by positivity : (0 : ℝ) ≤ 248 * |β|)
  have hc : h * ((Fintype.card (Cell n) : ℝ) - (box (2*n+1)).card) ≤
      700 * (h^2 * V) :=
    (mul_le_mul_of_nonneg_left ((complement_le hn).trans hw) hh.le).trans
      (mul_le_of_le_one_left (by unfold V; positivity) hle)
  have hz : z ∈ Set.Icc (0:ℝ) 1 := spontaneousMagnetization_mem_Icc N β
  have hd := (mul_le_mul_of_nonneg_right hc hz.1).trans
    (mul_le_of_le_one_right (by unfold V; positivity) hz.2)
  have hM : M e ≤ ‖M‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le M e))
  have ha : M e - z ≤ a := (sub_le_sub_right hM z).trans (le_max_left _ _)
  have hu := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ha
    (Nat.cast_nonneg (Fintype.card (Cell n)))).trans (mul_le_mul_of_nonneg_right
      (volume_le n) (show 0 ≤ a from le_max_right _ _))) hh.le
  change 248 * |β| * ((box (2*n+1) \ box (2*n)).card : ℝ) +
    h * ((Fintype.card (Cell n) : ℝ) - (box (2*n+1)).card) +
    h * ((Fintype.card (Cell n) : ℝ) * M e) - h * (box (2*n+1)).card * z ≤
      ((248 * |β| + 2) * 700 * h + 216 * a) * h * V
  linarith only [hs,hc,hd,hu]

theorem eventual_errorTerm_sub (β : ℝ) (e : Fin N) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, errorTerm β (quotient (m^2)) e (1/m) (2*m^2) -
      1/(m:ℝ) * (box (2*m^2+1)).card * spontaneousMagnetization N β ≤
      δ^2 * (1/(m:ℝ)) * (box (m^2)).card := by
  have hh : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ht := (hh.const_mul ((248 * |β| + 2) * 700)).add
    ((tendsto_field_excess β e).const_mul 216)
  rw [mul_zero,mul_zero,zero_add] at ht
  filter_upwards [ht.eventually_le_const (sq_pos_of_pos hd),eventually_gt_atTop 0] with m h hm
  exact (errorTerm_sub_upper β e hm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end

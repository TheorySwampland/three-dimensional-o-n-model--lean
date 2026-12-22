module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result

/-! Close the induction by choosing a single constant large enough for
the bounded distances, comparable distances and the sublinear feedback. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Filter Bridge Threshold
open StatisticalMechanics (free_unique)
open StatisticalMechanics.PhaseDiagram (abs_spinTwoPoint_le_one)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Qualification (amplitude amplitude_antitone amplitude_pos)
open Charge.Tail (radius)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i j m D : ℕ} {ρ Z : ℝ}

private theorem feedback (hm : 3 ≤ m) (A B : ℝ) :
    ∀ᶠ Z : ℝ in atTop, A + B * Z^(1/(m:ℝ)) ≤ Z := by
  have ht : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hp : 0 < 1 - 1/(m:ℝ) := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht)).mpr ht)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*A),
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (2*B))] with Z hz ha hb
  have he : Z^(1 - 1/(m:ℝ)) * Z^(1/(m:ℝ)) = Z := by
    rw [← Real.rpow_add hz,sub_add_cancel,Real.rpow_one]
  linarith only [ha,he,mul_le_mul_of_nonneg_right hb (show 0 ≤ Z^(1/(m:ℝ)) by positivity)]

private theorem initial (hν : IsFreeBoundaryState betaChi ν) (hi : i ≤ j)
    (hZ : 2*factor / amplitude ν (2^j) ≤ Z) (ρ : ℝ) : Control ν ρ i Z := by
  intro u v _ hv
  have hD : 0 < radius v := Nat.cast_pos (α := ℝ) |>.mp (by
    rw [cast_radius]; exact lt_of_lt_of_le (by positivity) hv)
  have hu : twoPoint ν u ≤ 1 := (le_abs_self _).trans (abs_spinTwoPoint_le_one ν _)
  have ht : 0 ≤ Bridge.deficit ν 0 0 u v := by
    rw [free_unique hν free_at_chi]; exact deficit_nonneg betaChi_pos.le _ _ _ _
  rw [Bridge.deficit,sub_zero,sub_zero,← twoPoint_eq] at ht
  have hh : fourPoint ν 0 0 u v ≤ 2 * twoPoint ν v := by
    linarith only [ht,mul_le_mul_of_nonneg_right hu (twoPoint_nonneg hν v)]
  have he : amplitude ν (2^j) ≤ width ν ρ i :=
    (amplitude_antitone hν (Nat.pow_le_pow_right (by decide) hi)).trans
      (Long.Range.self_le_dyadicWeight ..)
  have hp := amplitude_pos hν (2^j)
  have hf := factor_pos
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have ha := ((div_le_iff₀ hp).mp hZ).trans (mul_le_mul_of_nonneg_left he hz.le)
  calc
    _ ≤ 2 * (factor * boxDensity ν (radius v)) := hh.trans
      (mul_le_mul_of_nonneg_left (point_near hν hD (by rw [cast_radius]; linarith [norm_nonneg v]))
        (by norm_num))
    _ = 2 * factor * boxDensity ν (radius v) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ha (boxDensity_pos hν hD).le).trans_eq (by ring)

private theorem comparable (hν : IsFreeBoundaryState betaChi ν)
    (hZ : 8 * 32^ρ * (pointDecayConstant * 64^3) ≤ Z) (hi : 5 ≤ i)
    {u v : Site} (hu : (2:ℝ)^i ≤ ‖u‖) (hv : (2:ℝ)^i ≤ ‖v‖)
    (hD : 0 < D) (hd : (D:ℝ) ≤ 64*(2:ℝ)^i) :
    fourPoint ν 0 0 u v ≤ Z * boxDensity ν D * width ν ρ i := by
  have hb (x : Site) (h : (2:ℝ)^i ≤ ‖x‖) :
      twoPoint ν x ≤ pointDecayConstant * 64^3 * boxDensity ν D := by
    have := twoPoint_le_density hν hD (by decide : 0 < 64) (x := x)
      (by rw [Nat.cast_ofNat]; linarith only [h,hd])
    simpa using this
  have hw := width_pos hν ρ i
  have hx := boxDensity_pos hν hD
  have ht := local_estimate hν hi (by linarith [norm_nonneg u] : (2:ℝ)^i ≤ 8*‖u‖)
    (by linarith [norm_nonneg v] : (2:ℝ)^i ≤ 8*‖v‖) ρ
  refine (ht.trans (mul_le_mul_of_nonneg_left (add_le_add (hb u hu) (hb v hv))
    (by positivity))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hZ hx.le) hw.le)

theorem control (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ i, Control ν ρ i Z := by
  obtain ⟨m,hm,hm',_,hg⟩ := exists_order hρ' 1
  obtain ⟨K,hK,hh⟩ := first_bound hν hρ hm hg
  obtain ⟨c,hc,hs⟩ := inner_volume
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hs.and (eventually_ge_atTop 5))
  obtain ⟨Z,hZ,ha,hb,hf⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (2*factor / amplitude ν (2^j))).and
    ((eventually_ge_atTop (8 * 32^ρ * (pointDecayConstant * 64^3))).and
      (feedback hm' (32 * 32^ρ * factor) (160^3*K*factor/c))))).exists
  refine ⟨Z,hZ,fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases le_total i j with hij|hji
    · exact initial hν hij ha ρ
    obtain ⟨⟨S,hS,h⟩,hi⟩ := hj i hji
    intro u v hu hv
    have hD : 0 < radius v := Nat.cast_pos (α := ℝ) |>.mp (by
      rw [cast_radius]; exact lt_of_lt_of_le (by positivity) hv)
    rcases le_total (radius v:ℝ) (64*(2:ℝ)^i) with hd|hd
    · exact comparable hν hb hi hu hv hD hd
    obtain ⟨p,q,hp,hq,he⟩ := orient hν u v (cast_radius v).symm
    rw [he]
    exact (remote_bound hν hK hh hc hi hS h hZ ih hD hd (hp.symm ▸ hu : (2:ℝ)^i ≤ ‖p‖) hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (boxDensity_pos hν hD).le)
        (width_pos hν ρ i).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end

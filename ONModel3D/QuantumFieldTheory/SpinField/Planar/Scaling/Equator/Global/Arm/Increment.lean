module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Scale

/-! Send the second arm to infinity only after fixing the radius.
The remaining error at a finite arm is bounded by a secant through
the origin of the undivided tube excess. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse


variable {S : Finset Sweep.Site → ℝ} {b v w : ℝ}

def joint (S : Finset Sweep.Site → ℝ) (v w t : ℝ) : ℝ :=
  contact S (exp t) (exp t*v) (exp t*w)

theorem long_limit (hs : StripEntropy S b) (hv : 0 ≤ v) (t : ℝ) :
    Tendsto (fun w => joint S v w t) atTop (𝓝 (Tube.arm S v t)) :=
  (tendsto_contact hs.submod hs.translate hs.nonneg _ (mul_nonneg (exp_pos _).le hv)).comp
    (tendsto_id.const_mul_atTop (exp_pos t))

theorem error (hs : StripEntropy S b) (hv : 0 ≤ v) (hw : 0 < w) (t : ℝ) :
    0 ≤ Tube.arm S v t - joint S v w t ∧
      Tube.arm S v t - joint S v w t ≤ v/w * Tube.arm S w t := by
  refine ⟨sub_nonneg.mpr (contact_le_excess hs.submod hs.translate hs.nonneg _
    (by positivity) (by positivity)),?_⟩
  rw [joint,Tube.contact_eq hs hv hw.le]
  have hz : Tube.arm S 0 t = 0 := by simp [Tube.arm]
  have hpos := add_pos_of_nonneg_of_pos hv hw
  have hl := (Tube.arm_concave hs t).antitoneOn_slope_gt self_mem_Ici
    (show w ∈ {u ∈ Ici (0:ℝ) | 0 < u} from ⟨hw.le,hw⟩)
    (show v+w ∈ {u ∈ Ici (0:ℝ) | 0 < u} from ⟨hpos.le,hpos⟩)
    (le_add_of_nonneg_left hv)
  simp only [slope_def_field,hz,sub_zero] at hl
  rw [div_le_div_iff₀ hpos hw] at hl
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  linarith only [hl]

def Sublinear (S : Finset Sweep.Site → ℝ) : Prop :=
  ∃ B > (0:ℝ), ∀ᶠ t in atTop, ∀ p : ℝ, 4 ≤ p → Tube.arm S (p^2) t ≤ B*p

theorem Sublinear.approximate (h : Sublinear S) (hs : StripEntropy S b)
    {V ε : ℝ} (hε : 0 < ε) :
    ∃ w > (0:ℝ), ∀ᶠ t in atTop, ∀ v ∈ Icc 0 V,
      |Tube.arm S v t - joint S v w t| < ε := by
  obtain ⟨B,hB,hb⟩ := h
  let p := max 4 (V*B/ε + 1)
  have hp : 4 ≤ p := le_max_left ..
  have hp' : 0 < p := by linarith only [hp]
  have he : V*B/ε < p := (lt_add_one _).trans_le (le_max_right ..)
  refine ⟨p^2,by positivity,?_⟩
  filter_upwards [hb] with t ht v hv
  obtain ⟨hn,hm⟩ := error hs hv.1 (show 0 < p^2 by positivity) t
  rw [abs_of_nonneg hn]
  refine (hm.trans (mul_le_mul_of_nonneg_left (ht p hp)
    (div_nonneg hv.1 (by positivity)))).trans_lt ?_
  rw [show v/p^2 * (B*p) = v*B/p by field_simp, div_lt_iff₀ hp',mul_comm ε]
  exact (mul_le_mul_of_nonneg_right hv.2 hB.le).trans_lt ((div_lt_iff₀ hε).mp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm
end

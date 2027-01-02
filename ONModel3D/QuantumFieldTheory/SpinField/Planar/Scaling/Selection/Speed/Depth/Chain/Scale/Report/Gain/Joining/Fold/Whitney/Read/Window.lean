module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Both arguments lie in the same smaller disk at logarithmic depth. Requiring a sufficiently high power of the physical scale compensates the chosen exponential accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Filter Asymptotics Finset Real TreeJet WordJet PowerSeries
open Meet (PositiveScale depth window lower_depth)
open scoped Classical Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {D k j : ℕ}
    {K C M : ℝ}

theorem depth_top (hw : PositiveScale l w) (hD : 1 ≤ D) : Tendsto (depth w D) l atTop := by
  refine tendsto_atTop.2 fun d => ?_
  filter_upwards [hw.window_top.eventually_ge_atTop (d:ℝ)] with s hs
  exact Nat.cast_le (α := ℝ) |>.mp (hs.trans ((le_mul_of_one_le_left
    ((Nat.cast_nonneg _).trans hs) (Nat.one_le_cast.mpr hD)).trans (lower_depth w D s)))

def slope (D : ℕ) := 1/(8*((D:ℝ)+1))

theorem slope_pos (D : ℕ) : 0 < slope D := by unfold slope; positivity

theorem fits (hw : PositiveScale l w) (D : ℕ) (C : ℝ) :
    ∀ᶠ s in l, ∀ k, C*w s ≤ scale (slope D) k (depth w D s) := by
  have h := tendsto_exp_atTop.comp (hw.window_top.const_mul_atTop (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [hw.pos,hw.upper_depth D,h.eventually_ge_atTop C,
    hw.window_top.eventually_ge_atTop 2] with s hs hu hc hv k
  have h₀ := mul_le_mul_of_nonneg_left hu (slope_pos D).le
  rw [← mul_assoc,show slope D*((D:ℝ)+1) = 1/8 by unfold slope; field_simp] at h₀
  have h₁ := mul_le_mul_of_nonneg_right (div_le_self (slope_pos D).le
    (show 1 ≤ (k:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (Nat.cast_nonneg (α := ℝ) (depth w D s))
  refine (mul_le_mul_of_nonneg_right hc hs.le).trans ?_
  rw [Function.comp_apply,scale,Arm.test,← exp_sub]
  have he : exp ((1/4:ℝ)*window w s)*w s = exp ((1/4:ℝ)*window w s+log (w s)) := by
    rw [exp_add,exp_log hs]
  rw [he,exp_le_exp]
  have hm : log (w s) = 1 - window w s := by unfold window; ring
  linarith only [h₀,h₁,hv,hm]

theorem disk {t : ℝ} (ht : 0 < t) (x : X) (hx : ‖x‖ ≤ t) :
    ∃ z, ‖z‖ ≤ 1 ∧ t • z = x := by
  refine ⟨t⁻¹ • x,?_,smul_inv_smul₀ ht.ne' x⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_le_iff₀ ht,mul_one]
  exact hx

theorem transport (hw : PositiveScale l w) (hd : d =O[l] w) (D : ℕ) (K : ℝ) :
    ∀ᶠ s in l, ∀ k : ℕ, ∀ y, ‖y‖ ≤ K*w s →
      ∃ x x', ‖x‖ ≤ 1 ∧ ‖x'‖ ≤ 1 ∧
        scale (slope D) k (depth w D s) • x = d s + y ∧
        scale (slope D) k (depth w D s) • x' = y := by
  obtain ⟨C,hc⟩ := hd.bound
  filter_upwards [hw.pos,hc,fits hw D (C+K),fits hw D K] with s hs hd' hp hq k y hy
  rw [Real.norm_of_nonneg hs.le] at hd'
  have hz := (norm_add_le _ _).trans (add_le_add hd' hy)
  rw [← add_mul] at hz
  obtain ⟨x,hx,hx'⟩ := disk (scale_pos ..) _ (hz.trans (hp k))
  obtain ⟨z,hu,hu'⟩ := disk (scale_pos ..) _ (hy.trans (hq k))
  exact ⟨x,z,hx,hu,hx',hu'⟩

theorem demand (hw : PositiveScale l w) (D : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, ∀ᶠ s in l, w s^n ≤ exp (-M*depth w D s) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M*((D:ℝ)+1))
  refine ⟨n,?_⟩
  filter_upwards [hw.pos,hw.upper_depth D,hw.window_top.eventually_ge_atTop 2] with s hs hu hv
  have h₀ := mul_le_mul_of_nonneg_left hu hM.le
  have h₁ := mul_le_mul_of_nonneg_right hn.le ((by norm_num : (0:ℝ) ≤ 2).trans hv)
  have h₂ := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)
  rw [show w s^n = exp (n*log (w s)) by rw [exp_natCast_mul,exp_log hs],exp_le_exp]
  unfold window at h₀ h₁ h₂
  linarith only [h₀,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Sweep.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At two, the right shoulder either sees the unswept floor
or the already swept half meridian. Subsequent transverse frames
are strictly inside the reflecting disk. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep

open Real Set Metric
open Strong.Edge (coord band)

variable {z : ℂ} {t a e : ℝ} {W B : Set ℂ}

theorem horizontal (hz : z ∈ band (t:ℂ) 1 a e) :
    e*(z.re-t) ∈ Ioo (12*a) (18*a) := by
  have h := hz.1
  rwa [coord_real,Complex.ofReal_re] at h

theorem in_frame (ha : 0 < a) (he : |e| = 1) (hz : z ∈ band (t:ℂ) 1 a e) :
    z ∈ ball (t:ℂ) (24*a) :=
  mem_ball.mpr ((Pivot.Collar.bounds he hz).2.trans_lt (by linarith only [ha]))

theorem sides (h : Range B) (hw : IsOpen W) (ht : 0 < t) (ha : a ∈ Icc (t/10^12) (t/10000))
    (hi : ball (t:ℂ) (24*a) ⊆ W)
    (hd : t = 2 ∨ t+24*a ≤ 2) : Sides (region W B t) (t:ℂ) 1 a := by
  have hp : 0 < a := by linarith only [ht,ha.1]
  refine ⟨hp,region_open h hw _,flat ht.le hp (by linarith only [ha.1]) hi _ _,?_⟩
  intro e he
  have hh (z : ℂ) (hz : z ∈ band (t:ℂ) 1 a e) := hi (in_frame hp he hz)
  rcases (abs_eq zero_le_one).mp he with rfl|rfl
  · by_cases heq : t = 2 ∧ B = innerDisk
    · refine (bottom_shoulder _ _ hp).change fun z hz => original (hh z hz)
        (by linarith only [(horizontal hz).1,ht,hp]) (.inr ?_)
      rw [heq.2]
      intro hm
      have ht' : ‖z-1‖ < 1 := mem_ball_iff_norm.mp hm
      have hi' := Complex.re_le_norm (z-1)
      rw [Complex.sub_re,Complex.one_re] at hi'
      linarith only [ht',hi',heq.1,(horizontal hz).1,hp]
    refine (roof_shoulder _ ht.le hp (by linarith only [ha.1])).change fun z hz =>
      turned (hh z hz) (.inr ⟨?_,by linarith only [(horizontal hz).1,hp]⟩)
    rcases hd with h₂|h₂
    · rw [h.resolve_left (fun hB => heq ⟨h₂,hB⟩)]
      trivial
    exact h.window (by linarith only [ha.2,ht]) h₂ (in_frame hp he hz)
  refine (bottom_shoulder _ _ hp).change fun z hz => original (hh z hz)
    (by linarith only [(horizontal hz).2,ha.2,ht]) (.inl ?_)
  linarith only [(horizontal hz).1,hp]

theorem last_sides (h : Range B) (hw : IsOpen W) (ht : t ∈ Ioc (0:ℝ) (1/10^8))
    (hi : ball 0 (24*t) ⊆ W) : Sides (region W B t) 0 1 t := by
  have hi' : ball ((0:ℝ):ℂ) (24*t) ⊆ W := by rwa [Complex.ofReal_zero]
  have hf := flat (le_refl (0:ℝ)) ht.1 (by linarith only [ht.1]) hi' B t
  rw [Complex.ofReal_zero] at hf
  refine ⟨ht.1,region_open h hw _,hf,?_⟩
  intro e he
  have hh : Shoulder roof 0 1 t e := by
    simpa only [Complex.ofReal_zero] using
      roof_shoulder e (le_refl (0:ℝ)) ht.1 (by linarith only [ht.1])
  refine hh.change fun z hz => turned (hi (mem_ball.mpr
    ((Pivot.Collar.bounds he hz).2.trans_lt (by linarith only [ht.1])))) ?_
  have hx := hz.1.1
  rw [coord_real,Complex.zero_re,sub_zero] at hx
  rcases (abs_eq zero_le_one).mp he with rfl|rfl
  · refine .inr ⟨h.contains ?_,by linarith only [ht.1,hx]⟩
    have hn := (Pivot.Collar.bounds (by norm_num : |(1:ℝ)|=1) hz).2
    rw [dist_zero_right] at hn
    have hs : ‖z-1‖^2 = ‖z‖^2-2*z.re+1 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.one_re,Complex.one_im]
      ring
    rw [innerDisk,mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,hs]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,
      mul_le_mul_of_nonneg_right ht.2 ht.1.le,ht.1,hx]
  exact .inl (by linarith only [hx,ht.1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep
end

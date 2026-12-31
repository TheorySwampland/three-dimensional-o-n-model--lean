module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Sweep.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each half meridian, the horizontal cutting positions decay
geometrically from two down to the scale of a protected tip. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep

open Real Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {Z : VonNeumannAlgebra H}
    {W B : Set ℂ} {C ε t a b : ℝ}
local notation "𝓜" => planeNet G.net

theorem height (n : ℕ) : Pivot.position 2 n ∈ Ioc (0:ℝ) (2-2/10000) :=
  Pivot.position_mem two_pos _

theorem small (hε : 0 < ε) :
    Pivot.position 2 (Pivot.count (ε/2)) ≤ ε/100 := by
  have hh : Pivot.ratio ≤ exp (-1/10^12) := by
    unfold Pivot.ratio
    linarith only [Real.add_one_le_exp (-1/10^12)]
  let n := Pivot.count (ε/2)
  have he := pow_le_pow_left₀ (by norm_num [Pivot.ratio] : 0 ≤ Pivot.ratio) hh n
  rw [← exp_natCast_mul] at he
  have hn : 10^12*log (100/(ε/2)) ≤ (n:ℝ) := Nat.le_ceil _
  have hm : (n:ℝ) * (-1/10^12) ≤ -log (100/(ε/2)) := by linarith only [hn]
  have ht := he.trans (exp_le_exp.mpr hm)
  rw [exp_neg,exp_log (by positivity),inv_div] at ht
  change Pivot.ratio^n*(2-2/10000) ≤ _
  linarith only [ht,hε]

theorem count_le (hε : ε ∈ Ioc (0:ℝ) (1/10^8)) :
    (Pivot.count (ε/2):ℝ)+2 ≤ 10^20*log (exp 1/ε) := by
  have hp := hε.1
  have hh := Pivot.count_le (show ε/2 ∈ Ioc (0:ℝ) 1 from
    ⟨by positivity,by linarith only [hε.2]⟩)
  rw [log_div (exp_pos _).ne' (by positivity),log_div hp.ne' (by norm_num),log_exp] at hh
  rw [log_div (exp_pos _).ne' hp.ne',log_exp]
  linarith only [hh,log_nonpos hp.le (show ε ≤ 1 by linarith only [hε.2]),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

variable (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (h : Window G W Z ε) (hb : Range B) (hu : Pivot.Uniform x (planeNet G.net) C)

include m hr v h hb hu

theorem read (ht : t ∈ Ioc (0:ℝ) 2) (ha : a ∈ Icc (t/10^12) (t/10000))
    (hi : t = 2 ∨ t+24*a ≤ 2) (hl : t-a ≤ b) (hd : b ≤ t) :
    chargeAt x (𝓜 (region W B t)) (𝓜 (region W B b)) Z ≤ ENNReal.ofReal C := by
  have hf : ball (t:ℂ) (24*a) ⊆ ball (t:ℂ) (t/100) :=
    ball_subset_ball (by linarith only [ht.1,ha.2])
  refine Orbit.step hu m v hr (sides hb h.opened ht.1 ha (hf.trans (h.room t ht)) hi)
    ?_ (by linarith only [ha.2,ht.2]) (region_rim m hr hb h.rim t)
    (region_open hb h.opened b) (anti W B hd) (short_step ht.1 ha.1 hl)
    (h.far.mono (m.planar.isotone (region_sub _ _ _)) le_rfl)
    ((h.frame _ ht).mono le_rfl (m.planar.isotone hf))
  rw [Complex.norm_real,Real.norm_of_nonneg ht.1.le]
  linarith only [ht.2]

theorem first : chargeAt x (𝓜 (region W B 2)) (𝓜 (region W B (Pivot.position 2 0))) Z ≤
    ENNReal.ofReal C := by
  rw [Pivot.position_zero]
  exact read (a := 2/10000) m hr v h hb hu ⟨two_pos,le_rfl⟩
    ⟨by norm_num,le_rfl⟩ (.inl rfl) le_rfl (by norm_num)

theorem middle (n : ℕ) :
    chargeAt x (𝓜 (region W B (Pivot.position 2 n))) (𝓜 (region W B (Pivot.position 2 (n+1)))) Z ≤
      ENNReal.ofReal C := by
  rw [Pivot.position_succ]
  obtain ⟨ht,hh⟩ := height n
  exact read (a := Pivot.position 2 n/10^8) m hr v h hb hu ⟨ht,by linarith only [hh]⟩
    ⟨by linarith only [ht],by linarith only [ht]⟩ (.inr (by linarith only [hh]))
    (by linarith only [ht]) (by linarith only [ht])

theorem last (ht : t ∈ Ioc 0 (ε/100)) :
    chargeAt x (𝓜 (region W B t)) (𝓜 (region W B 0)) Z ≤ ENNReal.ofReal C := by
  have hi : ball (0:ℂ) (24*t) ⊆ ball 0 ε := ball_subset_ball (by linarith only [ht.1,ht.2])
  refine Orbit.step hu m v hr (last_sides hb h.opened ⟨ht.1,?_⟩ (hi.trans h.origin))
    (by norm_num) ?_ (region_rim m hr hb h.rim _) (region_open hb h.opened _)
    (anti W B ht.1.le) (last_step ht.1)
    (h.far.mono (m.planar.isotone (region_sub _ _ _)) le_rfl)
    (h.last.mono le_rfl (m.planar.isotone hi))
  all_goals linarith only [ht.2,h.size.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep
end

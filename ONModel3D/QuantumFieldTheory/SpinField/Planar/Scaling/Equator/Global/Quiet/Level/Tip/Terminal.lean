module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Measurement
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The terminal strip consumes the small-scale bound on one
complete two-circle motion. For each fixed field strength the
constant is independent of the mesh and the subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set Biarc Filter MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {l T h d u w A a b : ℝ}

local notation "𝓜" => planeNet G.net

theorem Allow.relax {f : ℝ × ℝ → ℝ≥0∞} (h : Allow f a) (hab : a ≤ b) : Allow f b := by
  obtain ⟨ha,g,hm,hi,hc⟩ := h
  exact ⟨ha.trans hab,g,hm,hi,hc.trans (ENNReal.ofReal_le_ofReal hab)⟩

def Total (x : H) (M : Set ℂ → VonNeumannAlgebra H) (l w a : ℝ) :=
  ∀ e : ℝ, ∀ he : e^2 = 1,
    (∫⁻ p in launch, (Frame.origin e he).full x M p w l) ≤ ENNReal.ofReal a

variable [TopologicalSpace.SeparableSpace H]

theorem terminal_allow (m : Seamless 𝓜) (c : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T)) (hl : Duration l)
    (ha : 0 ≤ a) (hf : Total (ξ T) 𝓜 l w a) (hw : w ∈ Biarc.small) (hw' : 0 < w)
    (hd : d ∈ Ioc 0 u) (hu : 32*u ≤ w) (hh : 4*w ≤ h) (hs : h+d ≤ 1)
    (ht : 10240*d*u/w^2 ≤ l/2) :
    Allow (terminal (ξ T) 𝓜 h d u) (655360*d*u*a/(l*w^2)) := by
  let t := 10240*d*u/w^2
  have hp := hd.1
  have hq := hd.1.trans_le hd.2
  have ht' : t ∈ Ioc 0 (l/2) := ⟨by unfold t; positivity,ht⟩
  have hi : Frame.width w t = 20*d*u := by
    unfold Frame.width t
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hw'.ne')]
    ring
  have he (e : ℝ) (he : e^2 = 1) := fee_allow m c hΩ hr v he
    (f := Frame.origin e he) rfl hl hw hw' ht' ha (hf e he)
  have h₁ := (he 1 (by norm_num)).add (he (-1) (by norm_num))
  rw [hi] at h₁
  refine (h₁.mono (fun z hz => terminal_fee m c hΩ hr v hd hu
    (by linarith only [hw.2]) hh hs hz)).relax ?_
  apply le_of_eq
  unfold t
  have := hl.pos
  field_simp
  ring

private theorem short_log (hh : h ∈ Ioc (0:ℝ) 1) :
    1 ≤ log (exp 1 / h) ∧ log (exp 1 / (h/4)) ≤ 5*log (exp 1 / h) := by
  have hp := hh.1
  rw [log_div (exp_pos _).ne' hp.ne',log_div (exp_pos _).ne' (by positivity),
    log_div hp.ne' (by norm_num),log_exp]
  have ht := log_nonpos hp.le hh.2
  exact ⟨by linarith only [ht],by linarith only [ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]⟩

private theorem short_price (hl : 0 < l) (ha : 0 ≤ A) (hh : h ∈ Ioc (0:ℝ) 1)
    (hd : 0 < d) (hu : u ∈ Ioc 0 (h ^ (9/8 : ℝ))) :
    655360*d*u*(A*(h/4)*log (exp 1 / (h/4)))/(l*(h/4)^2) ≤
      d*((13107200*A/l)*(h^(1/8:ℝ)*log (exp 1/h))) := by
  have hp := hh.1
  obtain ⟨hg,hg'⟩ := short_log hh
  have hn : 0 ≤ log (exp 1/h) := zero_le_one.trans hg
  have hi : u ≤ h^(1/8:ℝ)*h := by
    rw [← rpow_add_one hp.ne',show (1/8:ℝ)+1 = 9/8 by norm_num]
    exact hu.2
  calc
    _ ≤ 655360*d*u*(A*(h/4)*(5*log (exp 1/h)))/(l*(h/4)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hg' (by positivity)) (by have := hu.1; positivity))
        (by positivity)
    _ ≤ 655360*d*(h^(1/8:ℝ)*h)*(A*(h/4)*(5*log (exp 1/h)))/(l*(h/4)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

theorem terminal_rate (m : Seamless 𝓜) (c : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T)) (hl : Duration l) (ha : 0 ≤ A)
    (hf : ∀ᶠ w in 𝓝[>] (0:ℝ), Total (ξ T) 𝓜 l w (A*w*log (exp 1/w))) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u ∈ Ioc 0 (h ^ (9/8 : ℝ)), ∀ᶠ d in 𝓝[>] (0:ℝ),
      Allow (terminal (ξ T) 𝓜 h d u)
        (d*((13107200*A/l)*(h^(1/8:ℝ)*log (exp 1/h)))) := by
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun h : ℝ => h/4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hz.div_const 4,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh using div_pos hh (by norm_num)
  have hm := hz.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 1/8))
  rw [zero_rpow (by norm_num : (1/8:ℝ) ≠ 0)] at hm
  filter_upwards [self_mem_nhdsWithin,hw.eventually hf,
    hz.eventually_le_const (by norm_num : (0:ℝ) < 1/1000),
    hm.eventually_le_const (by norm_num : (0:ℝ) < 1/128)] with h hh hh' hs hs'
  have hp : 0 < h := hh
  change h ≤ 1/1000 at hs
  change h^(1/8:ℝ) ≤ 1/128 at hs'
  intro u hu
  have hi : 32*u ≤ h/4 := by
    have hi := hu.2
    rw [show (9/8:ℝ) = 1/8+1 by norm_num,rpow_add_one hp.ne'] at hi
    linarith only [hi,mul_le_mul_of_nonneg_right hs' hp.le]
  have ht := (((hz.const_mul 10240).mul_const u).div_const ((h/4)^2))
  rw [mul_zero,zero_mul,zero_div] at ht
  filter_upwards [self_mem_nhdsWithin,hz.eventually_le_const hu.1,
    ht.eventually_le_const (half_pos hl.pos)] with d hd hd' ht'
  have he : d ∈ Ioc 0 u := ⟨hd,hd'⟩
  have hh₁ : h ∈ Ioc (0:ℝ) 1 := ⟨hp,by linarith only [hs]⟩
  have hh₂ : 0 < log (exp 1/(h/4)) :=
    zero_lt_one.trans_le (short_log ⟨by positivity,by linarith only [hs]⟩).1
  exact (terminal_allow m c hΩ hr v hl (by positivity) hh'
    ⟨by positivity,by linarith only [hs]⟩ (by positivity) he hi (by linarith)
    (by linarith only [hs,hi,he.2]) ht').relax (short_price hl.pos ha hh₁ he.1 hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end

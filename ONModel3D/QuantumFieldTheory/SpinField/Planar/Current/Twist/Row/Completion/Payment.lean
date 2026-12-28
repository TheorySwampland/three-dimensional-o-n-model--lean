module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Final

/-! A strict test at the larger scale can have any positive price.
This also covers tests which lie below the floor in the definition
of the least eventual price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open Filter NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length
open Remote.Screen (Settings Sequence)
open NonGaussian.Budget (Segment)
open Region (place position)
open Weak (level)
open Displace (discount discount_pos)

abbrev critical : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩

def Supported (l i : ℕ) (K : ℝ) :=
  ∃ᶠ P : Side in atTop, Region.Witness P l (2^i) K

variable {l i j : ℕ} {K : ℝ} {J : List Segment}

theorem payment (hl : 4 ≤ l) (a : Settings l) (hij : j+a.r+a.r ≤ i)
    (hs : Critical.slidingConstant * (2:ℝ)^j ≤ 2^i)
    (hJ : Sequence critical a.w a.m a.k (j+a.r) (i-a.r) J)
    (hK : 0 < K) (hw : Supported l i K) :
    K / (2 * Region.price l (2^j)) ≤
      343 * (64 * Surface.factor (Surface.Short.small a.M) a.M J) *
        ((2:ℝ)^j / 2^i) * (X betaChi (2^i) / X betaChi (2^j)) *
        (2 * 6 * discount^J.length) := by
  have h₀ : 1 ≤ l := by omega
  have hsize : ∀ᶠ P : Side in atTop, 2*(l*2^i+1) < P.val :=
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop _)
  obtain ⟨P,hW,hp,hu,hfull⟩ := (hw.and_eventually
    (hsize.and ((Region.twice h₀ (2^j)).and (Region.eventual_full (2^i))))).exists
  obtain ⟨o,S,hS,q,hq,x,hx,hm,h,hh,v,hv,hv',f,hf,hf',hcap,hbad⟩ := hW
  have ht : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hi : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hfit : (l+2)*2^j ≤ 2^i :=
    ((Nat.mul_le_mul_right _ (by omega : l+2 ≤ l+2+3)).trans (a.low (j := j))).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h6 := (Nat.mul_le_mul_right _ (by omega : 6 ≤ l+2)).trans hfit
  have h4 := Nat.mul_le_mul_right (2^i) hl
  have hx' : position o x ∉ box (l*2^i) := fun hi => hx (Region.mem_iff.mpr hi)
  have hcard := (pow_pos (Nat.cast_pos.mpr hi : 0 < (↑((2:ℕ)^i) : ℝ)) 3).trans_le
    (Jump.tile_size hi).1
  obtain ⟨u,ha,he⟩ := Remote.Screen.charge (S := S) (hh := hh) hl a.radius (le_refl 7)
    ht h6 (by omega : 1 ≤ l+2) a.low hJ.bottom (a.high (by omega))
    hJ.admissible a.slow.plenty a.width hJ.short (a.layout hij hJ) a.trial hJ.window
    (Displace.Context.periodic (by omega) hq) (hfull o q hq.2.1) hx'
    (Region.position_step (by omega) o) hv.le (mul_pos hcard hm)
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hlevel : level betaChi (2^i) ≤ level betaChi (2^j) := by
    simpa only [one_mul] using Weak.level_slide hb ht
      (show (2:ℕ)^j ≤ 2^i from Nat.pow_le_pow_right (by decide) (by omega))
      (H := 1) (by simpa only [one_pow,one_mul,Nat.cast_pow,Nat.cast_two] using hs)
  have hq' : Fresh (ball (4*2^i) o) q :=
    ⟨hq.1,hq.2.1,fun _ hi => hq.2.2 _ (ball_mono o h4 hi)⟩
  have hpt := zero_lt_one.trans_le (Region.price_ge h₀ (2^j))
  have hpay := Removal.periodic_payment u hu hl (by omega) ht hfit (by omega) (by omega)
    (by positivity) (hS.mono_right (ball_mono o h4)) hq'
    (fun hy => hx (ball_mono o (by omega) hy)) hv hv' hf
    (hf'.trans (mul_le_mul_of_nonneg_right hlevel (Real.sqrt_nonneg _))) hcap ha
  have hU := mul_pos (by norm_num : (0:ℝ)<64)
    (Surface.factor_pos (Surface.Short.small a.M) a.M J)
  have hd := discount_pos
  have hr := Removal.ratio hb ht hi hK (mul_pos two_pos hpt) hU
    (by positivity : 0 ≤ 2 * 6 * discount^J.length) hm.le hf.le hbad hpay he
  simpa only [Nat.cast_pow,Nat.cast_two] using hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
end

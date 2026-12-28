module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Spectrum

/-! Translate by t - 1 and dilate back by t. These positive-time
maps compose by multiplication of the physical scale factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary

open Filter
open scoped Topology
open Selection.Threshold (Fiber level)
open Mixing (RegularHeat multiplier)
open Delete.Exterior (Motion System)
open Cross.Ratio (step)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {s t b d : ℝ} {J : ℕ} {x : P.E}

def flow (G : Motion P) (t : ℝ) : P.E →L[ℝ] P.E :=
  (G.L t⁻¹).comp (step G (t-1))

theorem back (G : Motion P) (ht : 0 < t) (x : P.E) :
    G.L t (flow G t x) = step G (t-1) x := by
  rw [flow,ContinuousLinearMap.comp_apply,G.product _ ht _ (by positivity),
    mul_inv_cancel₀ ht.ne',G.identity]

theorem undo (G : Motion P) (ht : 0 < t) (x : P.E) :
    G.L t⁻¹ (G.terminal t x) = G.terminal 1 x := by
  rw [Ratio.shift _ (by positivity) ht,inv_mul_cancel₀ ht.ne']

theorem twice (G : Motion P) (x : P.E) :
    flow G 2 x = G.L (2:ℝ)⁻¹ (G.H x) := by
  rw [flow,ContinuousLinearMap.comp_apply,show (2:ℝ)-1 = 1 by norm_num,Ratio.one]

variable (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
include h hn

theorem eigen (hx : x ∈ level P.heat d) :
    flow G 2 (G.terminal 1 x) = (2:ℝ)^(-d) • G.terminal 1 x := by
  have he := Ratio.radial h hn one_pos hx
  rw [Ratio.one,mul_one,multiplier,pow_one,map_smul] at he
  rw [twice,he,map_smul,undo G (by norm_num)]

include hh

theorem converse (he : flow G 2 (G.terminal 1 x) = (2:ℝ)^(-d) • G.terminal 1 x) :
    x ∈ level P.heat d := by
  apply recover h hn hh
  have hu := congrArg (G.L 2) he
  rwa [back G (by norm_num),show (2:ℝ)-1 = 1 by norm_num,Ratio.one,map_smul,
    Ratio.shift _ (by norm_num) one_pos,mul_one] at hu

theorem product (hs : 1 < s) (ht : 1 < t) (x : P.E) :
    flow G s (flow G t x) = flow G (s*t) x := by
  have hs' := zero_lt_one.trans hs
  have ht' := zero_lt_one.trans ht
  have he (v : P.E) := Ratio.covariant G (inv_pos.mpr ht') (mul_pos ht' (sub_pos.mpr hs)) v
  simp only [inv_mul_cancel_left₀ ht'.ne'] at he
  simp only [flow,ContinuousLinearMap.comp_apply,he]
  rw [G.product _ (by positivity) _ (by positivity),← Ratio.add h hn hh
    (sub_pos.mpr ht) (mul_pos ht' (sub_pos.mpr hs)),← mul_inv,
    show t-1 + t*(s-1) = s*t-1 by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord.Control
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The local quadratic remainder gives a global slope estimate on the full interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder

variable {X a d : ℝ} {f g : ℝ → ℝ}

theorem Smooth.slope (hf : Smooth X f) {x y : ℝ} (hx : x ∈ Icc 0 X) (hy : y ∈ Icc 0 X) :
    |f y-f x| ≤ 1/32*|y-x| := by
  choose! p hp he using hf.control
  have hd (u : ℝ) (hu : u ∈ Icc 0 X) : HasDerivWithinAt f (p u) (Icc 0 X) u := by
    apply HasDerivWithinAt.of_isLittleO
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Tendsto (fun v => 10000/X * |v-u|) (𝓝[Icc 0 X] u) (𝓝 0) := by
      simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun v : ℝ => v) (𝓝[Icc 0 X] u) (𝓝 u)).sub_const u).abs.const_mul (10000/X))
    filter_upwards [ht.eventually_le_const hc,self_mem_nhdsWithin] with v hv hv'
    simp only [Real.norm_eq_abs,smul_eq_mul,mul_comm (v-u) (p u)]
    refine (he u hu v hv').trans ?_
    rw [← sq_abs,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  exact (convex_Icc (0:ℝ) X).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun u hu => hp u hu) hx hy

theorem Smooth.regular (hf : Smooth X f) (hd : 0 < d) (hle : d ≤ X)
    {x : ℝ} (hi : ∀ t ∈ Icc (-(1/32*d)) (1/32*d), x+t ∈ Icc 0 X)
    (F : ℝ → ℝ) (he : ∀ t ∈ Icc (-(1/32*d)) (1/32*d), F (x+t) = f (x+t)) :
    Regular .curved 10000 d (1/32*d) F x := by
  choose! p hp hr using hf.control
  refine ⟨fun t => p (x+t),fun t ht => (hp _ (hi t ht)).trans (by norm_num),?_⟩
  intro u hu v hv
  rw [he _ hu,he _ hv]
  have hc := hr _ (hi u hu) _ (hi v hv)
  rw [add_sub_add_left_eq_sub] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) hd hle) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip
end

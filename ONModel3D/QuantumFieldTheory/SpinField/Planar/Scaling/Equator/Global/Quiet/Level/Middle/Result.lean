module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two window sizes and one coefficient suffice uniformly over
the source vectors. All constants are chosen before the time step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip
open Loop (patch)
open Refined.Cell (Seam rim_union rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped RealInnerProductSpace ENNReal Pointwise
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {a : Axis}
    {θ r q w t u h d L k : ℝ} {B : ℝ × ℝ → ℝ≥0∞}

local notation "𝓜" => planeNet G.net

open Filter
open scoped Topology

theorem Scale.late (s : Scale q w) (hL : 10^6 / (stride q w)^2 ≤ L) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Step q w L d := by
  have hw : 0 < w^2 / 10^8 := div_pos (sq_pos_of_pos s.wide) (by norm_num)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hw)] with d hd hh
  exact ⟨s,hd,by linarith only [show d < w^2/10^8 from hh],
    (div_le_iff₀ (sq_pos_of_pos s.inc)).mp hL⟩

theorem center (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hq : q ∈ Ioc 0 1) :
    ∃ w₀ w₁ L : ℝ, w₀ ∈ Ioc 0 q ∧ w₁ ∈ Ioc 0 q ∧ 0 < L ∧
      ∀ x, Vacuum x → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {a B},
        Allow B a → Rail.Pays x 𝓜 (4*w₀) w₀ (L*d) (L*d) 1 B →
        Rail.Pays x 𝓜 (4*w₁) w₁ (L*d) (L*d) 1 B →
        Allow (Tip.middle x 𝓜 h d q) (L*a) := by
  let u := min q (1/100)
  have hu : 0 < u := lt_min hq.1 (by norm_num)
  have hq' : u ≤ q := min_le_left _ _
  let w₀ := u/10^12
  have h₀ : Scale u w₀ :=
    ⟨hu,min_le_right _ _,div_pos hu (by norm_num),by unfold w₀; linarith⟩
  let w₁ := stride u w₀/100
  have h₁ : Scale u w₁ := h₀.next
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / stride u w₁)
  have he : 2 ≤ n*stride u w₁ := (div_le_iff₀ h₁.inc).mp hn.le
  let L := max ((n:ℝ)+1) (max (10^6 / (stride u w₀)^2) (10^6 / (stride u w₁)^2))
  have hL : (n:ℝ)+1 ≤ L := le_max_left _ _
  have ha : ∀ᶠ d in 𝓝[>] (0:ℝ), Step u w₀ L d :=
    h₀.late ((le_max_left _ _).trans (le_max_right _ _))
  have hb : ∀ᶠ d in 𝓝[>] (0:ℝ), Step u w₁ L d :=
    h₁.late ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨w₀,w₁,L,⟨h₀.wide,by linarith only [h₀.wide,h₀.narrow,hq']⟩,
    ⟨h₁.wide,by linarith only [h₁.wide,h₁.narrow,hq']⟩,
    lt_of_lt_of_le (by positivity) hL,fun x v => ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with h hh hl
  filter_upwards [ha,hb] with d hd₀ hd₁
  intro a B hB hp hq
  have hs := Allow.sum (n := n+1) (u := fun _ => B) (w := fun _ => a) (fun _ _ => hB)
  refine (hs.mono ?_).relax ?_
  · rintro ⟨θ,r⟩ hz
    have p : Plan θ r u w₀ w₁ h d L :=
      ⟨hz.1,hz.2,hd₀,hd₁,⟨le_of_lt hh,le_of_lt hl⟩,by unfold w₁; linarith only [h₀.inc]⟩
    exact p.center_cost m hr v hp hq he hq'
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right hL hB.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end

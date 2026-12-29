module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Packet.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Advance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Advance

/-! Remove an interior neutral packet at a single heated row.
The negative excess estimate and the surviving single leg use
the same law and the same weight as the shell insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd hiding ReadyAt PushAt
open Scaling.Collision.Replica hiding price
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open Length.Return (Active Path Control)
open Stress.Fusion.Odd (linkCost linkCost_nonneg linkCost_le markedWeight cost cost_one cost_pos
  back swap_pack Close packet factorAt divide_step)
open Length.Return.Odd (ReadyAt PushAt)
open scoped Topology

variable {ν : State} {μ : Path} {z : UnitFn} {Γ : Gauge} {u r ε H L C M T η h : ℝ}
    {A B : List Site} {w : Site} {n : ℕ} {S : Stack} {e : Point 2}

namespace Packet

theorem site_mark (hν : Active ν)
    (ha : Close n r u A B) (hw : Between n r w) (h : A.length = B.length + 1)
    (hl : ∀ i ∈ A, ∀ j ∈ B, |link ν z n i j| ≤ 256 * Γ.rate u)
    (hm : ∀ i ∈ A, |link ν z n i w| ≤ 256 * Γ.rate r) :
    Cloud.site ν z n A (B ++ [w]) ≤ linkCost B.length * (Γ.rate u) ^ B.length *
      (256 * Γ.rate r) := by
  let f (j : Site) := if j = w then 256*Γ.rate r else 256*Γ.rate u
  have ht := Γ.pos ha.pos
  have hr := Γ.pos hw.pos
  have hne (j) (hj : j ∈ B) : j ≠ w :=
    ne_of_apply_ne (point n) (dist_pos.mp
      ((div_pos hw.pos (by norm_num) : 0 < r/4).trans_le (hw.dist_inner (ha.minus j hj))))
  have hf : 0 ≤ f := fun j => by
    change 0 ≤ f j
    dsimp only [f]
    split <;> positivity
  have he : B.map f = B.map (fun _ => 256*Γ.rate u) :=
    List.map_congr_left fun j hj => ite_eq_right (hne j hj)
  have hb := Packet.weighted hν z n A (B ++ [w]) (fun _ => 1) f
    (fun _ => zero_le_one) hf (fun i hi j hj => by
      rw [one_mul]
      rcases List.mem_append.mp hj with hj | hj
      · rw [show f j = 256*Γ.rate u from ite_eq_right (hne j hj)]
        exact (le_abs_self _).trans (hl i hi j hj)
      · rw [List.mem_singleton.mp hj, show f w = 256*Γ.rate r from ite_eq_left rfl]
        exact (le_abs_self _).trans (hm i hi))
  rw [List.map_append, List.prod_append, he, List.map_const', List.map_const',
    List.prod_replicate, List.prod_replicate, one_pow, mul_one, List.map_singleton,
    List.prod_singleton, show f w = 256*Γ.rate r from ite_eq_left rfl, h] at hb
  exact hb.trans_eq (by rw [linkCost, mul_pow]; ring)

theorem mark_bound_of_control (hc : Control μ z Γ) (hr : 0 < r)
    (hcomp : Γ.Comparable r 16) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {A B w}, Close n r u A B → Between n r w →
      A.length = B.length + 1 →
        |markedWeight (μ n) z n Γ u A B w| ≤ 4096 * linkCost B.length := by
  filter_upwards [separated_link hc hu, Length.Return.Odd.link_bound_at hc hr] with n hl hm A B w ha hw h
  have hb := Packet.site_mark (hc.free n) ha hw h
    (fun i hi j hj => hl i j (ha.cross i hi j hj)) (fun i hi => hm i w (ha.plus i hi) hw)
  obtain ⟨hk,ht⟩ := kernel_inv_at hcomp hw
  have hp := pow_pos (Γ.pos hu) B.length
  rw [markedWeight, abs_div, abs_div, abs_of_pos hp, abs_of_pos hk,
    abs_of_nonneg (Length.Return.Odd.site_nonneg (hc.free n) ..), div_le_iff₀ hk, div_le_iff₀ hp]
  apply hb.trans
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp ht)
    (mul_nonneg (linkCost_nonneg B.length) hp.le)
  linarith only [hh]

end Packet

theorem factor_bound (hc : Control μ z Γ) (hr : 0 < r)
    (hcomp : Γ.Comparable r 16) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {A B w}, Close n r u A B → Between n r w →
      A.length = B.length + 1 → |factorAt (μ n) z n Γ u A B w| ≤ 2097152 := by
  filter_upwards [Packet.mark_bound_of_control hc hr hcomp hu] with n hb A B w ha hw hh
  rw [factorAt, abs_div, abs_of_pos (cost_pos _), div_le_iff₀ (cost_pos _)]
  exact (hb ha hw hh).trans (mul_le_mul (by norm_num) (linkCost_le _)
    (linkCost_nonneg _) (by norm_num))

theorem mark (h : ReadyAt μ z Γ C M T η H ε S) (d : ℕ) (hL : H ≤ L)
    (hr : 0 < r) (hc : Γ.Comparable r 16) (hε : 16*r ≤ ε) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {P N A B : List Site} {w : Site},
      Target n H L d P N → Between n r w → Close n r u A B →
      A.length = B.length + 1 → A.length + 1 + P.length ≤ d →
      B.length + 1 + N.length ≤ d →
      |markedAt S (μ n) z n Γ L P N (pack A) (pack B) w / Γ.rate u ^ B.length /
        Γ.kernel 0 (point n w) - markedWeight (μ n) z n Γ u A B w *
        singleAt S (μ n) z n Γ L P N w| ≤ 32 * price d T * (Γ.rate ε / Γ.rate r) := by
  filter_upwards [Budget.neutral h d hL hu,Budget.excess h d hL hu]
    with n hn he P N A B w ht hw hi hlen hp hq
  have ha := he ht (hi.excess hw hε) (by simpa [back] using hp)
    (by simpa [back] using hq) (by simp)
  have hf := hi.marked hw hε
  have hb := hn ht hf hf.reverse (by simp; omega) (by simpa using hq) (by simpa using hlen)
  have hs : foldedAt S (μ n) z n Γ L P N [(false, w)] [] = singleAt S (μ n) z n Γ L P N w :=
    folded_swap_at S (μ n) z n Γ L P N [(true, w)] []
  rw [hs] at hb
  obtain ⟨hk, hk'⟩ := kernel_inv_at hc hw
  rw [marked_split_at, swap_pack, swap_pack, markedWeight]
  have hm := mark_bound (pow_pos (Γ.pos hu) B.length) (Γ.pos hr) hk hk'
    (ha.trans_eq (show _ = price d T * Γ.rate ε * Γ.rate u ^ B.length by simp [back]))
    (hb.trans_eq (show _ = price d T * Γ.rate ε * Γ.rate u ^ B.length by simp))
  simpa only [Gate.pack,List.map_append,List.map_cons,List.map_nil,List.append_nil,
    List.cons_append,List.nil_append] using hm

theorem advance (hp : PushAt μ z Γ C M T η H ε S r h e) (d : ℕ) (hL : H ≤ L)
    (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {P N A B : List Site},
      Target n H L d P N → Close n r u A B → A.length = B.length + 1 →
      A.length + 1 + P.length ≤ d → B.length + 1 + N.length ≤ d →
      |packet (S.push r (Γ.shell 0 e r) (-h)) (μ n) z n Γ L P N u A B -
        (packet S (μ n) z n Γ L P N u A B - h * mean (Γ.shell 0 e r) n
          (fun w => factorAt (μ n) z n Γ u A B w * singleAt S (μ n) z n Γ L P N w))| ≤
      remainder d T M * h ^ 2 := by
  filter_upwards [Budget.step hp.new d hL hu,
    mark hp.old d hL hp.new.centered.pos hp.comparable hp.gap hu,
    hp.between] with n hs hm hb P N A B ht hi hlen h₁ h₂
  have ha := hs ht hi.clear (by simp [Gate.pack]; omega) (by simp [Gate.pack]; omega)
  rw [show (pack B).length = B.length by simp only [Gate.pack,List.length_map]] at ha
  have hh := hp.advance (pow_pos (Γ.pos hu) B.length) ha
    (fun w hw => hm ht (hb w hw) hi hlen h₁ h₂)
  exact divide_step (F := markedWeight (μ n) z n Γ u A B) (G := singleAt S (μ n) z n Γ L P N)
    (cost_one _) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end

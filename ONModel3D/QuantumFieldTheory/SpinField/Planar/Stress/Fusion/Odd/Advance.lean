module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Links
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Advance

/-!
# Passing a charged packet through one shell

One orientation of the auxiliary pair leaves a negative excess.
The other removes a neutral packet and leaves the single auxiliary
leg on the other replica. A length-dependent constant normalizes
this step without changing the single-leg recurrence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price pack mean
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology

variable {ν : State} {z : UnitFn} {Γ : Gauge} {u r ε H L C M T η h : ℝ}
    {S : Stack} {e : Point 2}

def packet (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Gauge) (L : ℝ)
    (P N : List Site) (u : ℝ) (A B : List Site) : ℝ :=
  foldedAt S ν z n Γ L P N (pack A) (pack B) / Γ.rate u ^ B.length / cost B.length

def factorAt (ν : State) (z : UnitFn) (n : ℕ) (Γ : Gauge) (u : ℝ)
    (A B : List Site) (w : Site) : ℝ :=
  markedWeight ν z n Γ u A B w / cost B.length

theorem factor_bound (hc : Ring.Control ν z Γ) (hr : 0 < r)
    (hcomp : Γ.Comparable r 16) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {A B w}, Close n r u A B → Between n r w →
      A.length = B.length + 1 → |factorAt ν z n Γ u A B w| ≤ 2097152 := by
  filter_upwards [mark_bound_of_control hc hr hcomp hu] with n hb A B w ha hw hh
  rw [factorAt, abs_div, abs_of_pos (cost_pos _), div_le_iff₀ (cost_pos _)]
  exact (hb ha hw hh).trans (mul_le_mul (by norm_num) (linkCost_le _)
    (linkCost_nonneg _) (by norm_num))

theorem mark (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hL : H ≤ L)
    (hr : 0 < r) (hc : Γ.Comparable r 16) (hε : 16*r ≤ ε) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {P N A B : List Site} {w : Site},
      Target n H L d P N → Between n r w → Close n r u A B →
      A.length = B.length + 1 → A.length + 1 + P.length ≤ d →
      B.length + 1 + N.length ≤ d →
      |markedAt S ν z n Γ L P N (pack A) (pack B) w / Γ.rate u ^ B.length /
        Γ.kernel 0 (point n w) - markedWeight ν z n Γ u A B w *
        singleAt S ν z n Γ L P N w| ≤ 32 * price d T * (Γ.rate ε / Γ.rate r) := by
  filter_upwards [Budget.neutral h d hL hu,Budget.excess h d hL hu]
    with n hn he P N A B w ht hw hi hlen hp hq
  have ha := he ht (hi.excess hw hε) (by simpa [back] using hp)
    (by simpa [back] using hq) (by simp)
  have hf := hi.marked hw hε
  have hb := hn ht hf hf.reverse (by simp; omega) (by simpa using hq) (by simpa using hlen)
  have hs : foldedAt S ν z n Γ L P N [(false, w)] [] = singleAt S ν z n Γ L P N w :=
    folded_swap_at S ν z n Γ L P N [(true, w)] []
  rw [hs] at hb
  obtain ⟨hk, hk'⟩ := kernel_inv_at hc hw
  rw [marked_split_at, swap_pack, swap_pack, markedWeight]
  have hm := mark_bound (pow_pos (Γ.pos hu) B.length) (Γ.pos hr) hk hk'
    (ha.trans_eq (show _ = price d T * Γ.rate ε * Γ.rate u ^ B.length by simp [back]))
    (hb.trans_eq (show _ = price d T * Γ.rate ε * Γ.rate u ^ B.length by simp))
  simpa only [Gate.pack,List.map_append,List.map_cons,List.map_nil,List.append_nil,
    List.cons_append,List.nil_append] using hm

private theorem divide_step {x y h E c : ℝ} (hc : 1 ≤ c) {D : Zone} {n : ℕ}
    {F G : Site → ℝ} (hh : |x - (y - h * mean D n (fun w => F w * G w))| ≤ E) :
    |x / c - (y / c - h * mean D n (fun w => F w / c * G w))| ≤ E := by
  have he : mean D n (fun w => F w / c * G w) = mean D n (fun w => F w * G w) * c⁻¹ := by
    unfold mean
    rw [← Ring.avg_mul]
    exact congrArg (Ring.avg n _ _) (funext fun w => by ring)
  rw [he, show x / c - (y / c - h * (mean D n (fun w => F w * G w) * c⁻¹)) =
    (x - (y - h * mean D n (fun w => F w * G w))) / c by ring, abs_div,
    abs_of_pos (zero_lt_one.trans_le hc)]
  exact (div_le_self (abs_nonneg _) hc).trans hh

theorem advance (hp : PushAt ν z Γ C M T η H ε S r h e) (d : ℕ) (hL : H ≤ L)
    (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {P N A B : List Site},
      Target n H L d P N → Close n r u A B → A.length = B.length + 1 →
      A.length + 1 + P.length ≤ d → B.length + 1 + N.length ≤ d →
      |packet (S.push r (Γ.shell 0 e r) (-h)) ν z n Γ L P N u A B -
        (packet S ν z n Γ L P N u A B - h * mean (Γ.shell 0 e r) n
          (fun w => factorAt ν z n Γ u A B w * singleAt S ν z n Γ L P N w))| ≤
      remainder d T M * h ^ 2 := by
  filter_upwards [Budget.step hp.new d hL hu,
    mark hp.old d hL hp.new.centered.pos hp.comparable hp.gap hu,
    hp.between] with n hs hm hb P N A B ht hi hlen h₁ h₂
  have ha := hs ht hi.clear (by simp [Gate.pack]; omega) (by simp [Gate.pack]; omega)
  rw [show (pack B).length = B.length by simp only [Gate.pack,List.length_map]] at ha
  have hh := hp.advance (pow_pos (Γ.pos hu) B.length) ha
    (fun w hw => hm ht (hb w hw) hi hlen h₁ h₂)
  exact divide_step (F := markedWeight ν z n Γ u A B) (G := singleAt S ν z n Γ L P N)
    (cost_one _) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform radial Lipschitz estimates, with an arbitrary index filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter
open Latitude (widths)

variable {ι : Type} {F : Filter ι} {f g : ι → ℝ → ℝ} {s : ι → ℝ}

def Bound (F : Filter ι) (f : ι → ℝ → ℝ) : Prop :=
  ∃ A ≥ (1:ℝ), ∀ᶠ i in F, Tight A (f i)

def Positive (F : Filter ι) (f : ι → ℝ → ℝ) : Prop :=
  ∃ A > (0:ℝ), ∀ᶠ i in F, ∀ r ∈ widths, A ≤ f i r

theorem diff {a : ℝ} {x : ℝ → ℝ} (h : Tight a x) {r t : ℝ}
    (hr : r ∈ widths) (ht : t ∈ widths) : |x r-x t| ≤ a*|r-t| :=
  (Real.dist_eq _ _).symm.trans_le (h.2 r hr t ht)

namespace Bound

theorem congr (h : Bound F f) (e : ∀ᶠ i in F, ∀ r ∈ widths, f i r = g i r) :
    Bound F g := by
  obtain ⟨A,ha,hf⟩ := h
  refine ⟨A,ha,?_⟩
  filter_upwards [hf,e] with i hi he
  exact ⟨fun r hr => (congrArg abs (he r hr).symm).trans_le (hi.1 r hr),
    fun r hr t ht => by rw [← he r hr,← he t ht]; exact hi.2 r hr t ht⟩

theorem const (x : ℝ) : Bound F (fun _ _ => x) := by
  refine ⟨1+|x|,le_add_of_nonneg_right (abs_nonneg _),Eventually.of_forall fun _ =>
    ⟨fun _ _ => le_add_of_nonneg_left zero_le_one,fun _ _ _ _ => ?_⟩⟩
  rw [dist_self]
  positivity

theorem scalar {x : ι → ℝ} {A : ℝ} (h : ∀ᶠ i in F, |x i| ≤ A) :
    Bound F (fun i _ => x i) := by
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  filter_upwards [h] with i hi
  refine ⟨fun _ _ => hi.trans (le_max_right ..),fun _ _ _ _ => ?_⟩
  rw [dist_self]
  positivity

theorem add (h : Bound F f) (k : Bound F g) : Bound F (fun i r => f i r + g i r) := by
  obtain ⟨A,ha,hf⟩ := h
  obtain ⟨B,hb,hg⟩ := k
  refine ⟨A+B,by linarith only [ha,hb],?_⟩
  filter_upwards [hf,hg] with i hi hj
  refine ⟨fun r hr => (abs_add_le ..).trans (add_le_add (hi.1 r hr) (hj.1 r hr)),?_⟩
  intro r hr t ht
  rw [add_mul]
  exact (dist_add_add_le ..).trans (add_le_add (hi.2 r hr t ht) (hj.2 r hr t ht))

theorem mul (h : Bound F f) (k : Bound F g) : Bound F (fun i r => f i r * g i r) := by
  obtain ⟨A,ha,hf⟩ := h
  obtain ⟨B,hb,hg⟩ := k
  have hp : 0 < A := zero_lt_one.trans_le ha
  have hq : 0 < B := zero_lt_one.trans_le hb
  refine ⟨2*A*B,by nlinarith only [mul_le_mul ha hb zero_le_one hp.le],?_⟩
  filter_upwards [hf,hg] with i hi hj
  constructor
  · intro r hr
    rw [abs_mul]
    exact (mul_le_mul (hi.1 r hr) (hj.1 r hr) (abs_nonneg _) hp.le).trans
      (by linarith only [mul_pos hp hq])
  intro r hr t ht
  rw [Real.dist_eq,show f i r*g i r - f i t*g i t =
    f i r*(g i r-g i t)+(f i r-f i t)*g i t by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hi.1 r hr) (diff hj hr ht) (abs_nonneg _) hp.le)
    (mul_le_mul (diff hi hr ht) (hj.1 t ht) (abs_nonneg _) (by positivity))).trans
    (by exact le_of_eq (by ring))

theorem neg (h : Bound F f) : Bound F (fun i r => -f i r) :=
  ((const (-1)).mul h).congr (Eventually.of_forall fun _ _ _ => neg_one_mul _)

theorem sub (h : Bound F f) (k : Bound F g) : Bound F (fun i r => f i r - g i r) :=
  (h.add k.neg).congr (Eventually.of_forall fun _ _ _ => (sub_eq_add_neg ..).symm)

theorem square (h : Bound F f) : Bound F (fun i r => (f i r)^2) :=
  (h.mul h).congr (Eventually.of_forall fun _ _ _ => (sq _).symm)

end Bound

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end

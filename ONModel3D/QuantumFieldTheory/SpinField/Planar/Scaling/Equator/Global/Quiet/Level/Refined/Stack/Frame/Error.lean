module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform control of the scaled difference between two radial functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter
open Latitude (widths)

variable {ι : Type} {F : Filter ι} {f g p q : ι → ℝ → ℝ} {s : ι → ℝ}

structure Close (F : Filter ι) (s : ι → ℝ) (f g : ι → ℝ → ℝ) : Prop where
  left : Bound F f
  right : Bound F g
  gap : Bound F (fun i r => (f i r-g i r)/s i)

namespace Close

theorem same (s : ι → ℝ) (h : Bound F f) : Close F s f f :=
  ⟨h,h,by simp only [sub_self,zero_div]; exact Bound.const _⟩

theorem add (h : Close F s f g) (k : Close F s p q) :
    Close F s (fun i r => f i r + p i r) (fun i r => g i r + q i r) :=
  ⟨h.left.add k.left,h.right.add k.right,
    (h.gap.add k.gap).congr (Eventually.of_forall fun _ _ _ => by ring)⟩

theorem sub (h : Close F s f g) (k : Close F s p q) :
    Close F s (fun i r => f i r - p i r) (fun i r => g i r - q i r) :=
  ⟨h.left.sub k.left,h.right.sub k.right,
    (h.gap.sub k.gap).congr (Eventually.of_forall fun _ _ _ => by ring)⟩

theorem mul (h : Close F s f g) (k : Close F s p q) :
    Close F s (fun i r => f i r * p i r) (fun i r => g i r * q i r) :=
  ⟨h.left.mul k.left,h.right.mul k.right,
    ((h.gap.mul k.left).add (h.right.mul k.gap)).congr (Eventually.of_forall fun _ _ _ => by ring)⟩

theorem square (h : Close F s f g) :
    Close F s (fun i r => f i r ^ 2) (fun i r => g i r ^ 2) := by
  simp only [sq]
  exact h.mul h

theorem fit (h : Close F s f g) {t : ι → ℝ}
    (hs : ∀ᶠ i in F, 0 < s i) (ht : ∀ A : ℝ, ∀ᶠ i in F, A*s i ≤ t i) :
    ∀ᶠ i in F, Tight (t i) (fun r => f i r - g i r) := by
  obtain ⟨A,_,hf⟩ := h.gap
  filter_upwards [hs,ht A,hf] with i hi hj hu
  constructor
  · intro r hr
    have hh := hu.1 r hr
    rw [abs_div,abs_of_pos hi,div_le_iff₀ hi] at hh
    exact hh.trans hj
  intro r hr u hv
  have hh := diff hu hr hv
  rw [← sub_div,abs_div,abs_of_pos hi,div_le_iff₀ hi,mul_right_comm] at hh
  rw [Real.dist_eq]
  exact hh.trans (mul_le_mul_of_nonneg_right hj (abs_nonneg _))

theorem positive (h : Close F s f g) (k : Positive F g)
    (hs : Tendsto s F (nhds 0)) (hp : ∀ᶠ i in F, 0 < s i) : Positive F f := by
  obtain ⟨c,hc,hg⟩ := k
  have he := h.fit (t := fun _ => c/2) hp (fun A => by
    have ha := hs.const_mul A
    rw [mul_zero] at ha
    exact ha.eventually (ge_mem_nhds (by positivity)))
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hg,he] with i hi hj r hr
  linarith only [hi r hr,(abs_le.mp (hj.1 r hr)).1]

theorem div (h : Close F s f g) (k : Close F s p q)
    (hp : Positive F p) (hq : Positive F q) :
    Close F s (fun i r => f i r / p i r) (fun i r => g i r / q i r) := by
  refine ⟨h.left.div k.left hp,h.right.div k.right hq,?_⟩
  refine ((h.gap.sub ((h.right.div k.right hq).mul k.gap)).div k.left hp).congr ?_
  filter_upwards [hp.event,hq.event] with i hi hj r hr
  have hx := hi r hr
  have hy := hj r hr
  rw [show (f i r/p i r - g i r/q i r) =
    ((f i r-g i r)-(g i r/q i r)*(p i r-q i r))/p i r by field_simp; ring]
  ring

theorem sqrt (h : Close F s f g) (hf : Positive F f) (hg : Positive F g) :
    Close F s (fun i r => √(f i r)) (fun i r => √(g i r)) := by
  have hx := h.left.sqrt hf
  have hy := h.right.sqrt hg
  refine ⟨hx,hy,(h.gap.div (hx.add hy) (hf.sqrt.add hg.sqrt)).congr ?_⟩
  filter_upwards [hf.event,hg.event] with i hi hj r hr
  have ha := hi r hr
  have hb := hj r hr
  rw [div_right_comm]
  apply congrArg (fun w : ℝ => w / s i)
  rw [div_eq_iff (by positivity : √(f i r)+√(g i r) ≠ 0),mul_comm (√_ - √_),← sq_sub_sq,
    Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]

end Close

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end

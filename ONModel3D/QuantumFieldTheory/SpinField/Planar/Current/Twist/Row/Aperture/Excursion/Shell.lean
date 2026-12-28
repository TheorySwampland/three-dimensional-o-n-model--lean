module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Row

/-! A cube meeting the shell has an intact enlargement whenever the
earlier prefixes stayed within half of the exit radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Scaling.Thermal.Length
open Critical (mem_box_norm)

def Room (N : ℕ) (o : Site) (r : ℕ) : Prop :=
  ∀ w : Site, dist w o ≤ 3*r → w ∈ box N

def Clean (q : ↥(box N) → ℝ) (o : Site) (r : ℕ) : Prop :=
  ∀ x : ↥(box N), (r:ℝ) ≤ 2 * dist x.val o → q x = 1

structure Shell (o z : Site) (r t u : ℕ) : Prop where
  inner : (r:ℝ) ≤ dist z o + t
  outer : dist z o ≤ 2*r
  buffer : 4*(t+u) ≤ r

variable {u s : ℕ}

theorem Room.mono (h : Room N o r) (hs : s ≤ r) : Room N o s :=
  fun w hw => h w (hw.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by norm_num)))

theorem clean_enter {p : ↥(box N) → ℝ} (he : Entered (graph N) 1 (outside o s) x p)
    (hs : 2*s ≤ r) : Clean p o r := by
  intro v hv
  have hs' : 2*(s:ℝ) ≤ r := by exact_mod_cast hs
  exact he.intact v (show (s:ℝ) ≤ dist v.val o by linarith only [hs',hv])

theorem Shell.ring (h : Shell o z r t u) {w : Site} (hw : dist w z ≤ u) :
    (r:ℝ) ≤ 2 * dist w o ∧ dist w o ≤ 3*r := by
  have hb : 4*((t:ℝ)+u) ≤ r := by exact_mod_cast h.buffer
  constructor
  · linarith only [hb,h.inner,hw,dist_triangle_left z o w,Nat.cast_nonneg (α := ℝ) r]
  · linarith only [hb,h.outer,hw,dist_triangle w z o,Nat.cast_nonneg (α := ℝ) r,
      Nat.cast_nonneg (α := ℝ) t]

theorem Shell.clear (h : Shell o z r t u) (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : Clean q o r)
    (hr : Room N o r) : Linear.Clear q z u := by
  refine ⟨hq,hq',fun v hv => hr _ (h.ring ?_).2,fun w hw => hc w (h.ring ?_).1⟩
  · rw [dist_eq_norm,add_sub_cancel_left]
    exact mem_box_norm.mp hv
  · rw [dist_eq_norm]
    exact mem_box_norm.mp hw

theorem Shell.far (h : Shell o z r t u) {w : Site} (hw : 4 * dist w o ≤ r) (hr : 0 < r) :
    (u:ℝ) < dist w z := by
  have hb : 4*((t:ℝ)+u) ≤ r := by exact_mod_cast h.buffer
  linarith only [h.inner,hb,hw,dist_triangle_left z o w,(show 0 < (r:ℝ) from Nat.cast_pos.mpr hr)]

theorem Shell.out (h : Shell o z r t u) (hr : 0 < r) (hx : 4 * dist x.val o ≤ r) :
    ¬ cube z u x := by
  rw [cube,mem_box_norm,← dist_eq_norm]
  exact not_le.mpr (h.far hx hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Depth
import Mathlib.Tactic.Linarith

/-! # One-jump profiles for the two directions of the sweep

The centered vertical coordinate ranges between −2R and 2R.
Only the middle interval moves. Reflecting the profile reverses
the motion and interchanges the two conditioning sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

def Simple (R e : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ η c : ℝ, |η| = 1 ∧ |c| ≤ 4*e ∧
    ∀ y : ℝ, g y = if η*y < 2*R/3 then 0 else c

def turn (g : ℝ → ℝ) (y : ℝ) := -g (-y)

theorem Simple.turn (h : Simple R e g) : Simple R e (Front.turn g) := by
  obtain ⟨η,c,hη,hc,hg⟩ := h
  refine ⟨-η,-c,by rw [abs_neg,hη],by rw [abs_neg]; exact hc,?_⟩
  intro y
  rw [Front.turn,hg]
  simp only [mul_neg,neg_mul]
  split <;> simp

theorem Simple.measurable (h : Simple R e g) : Measurable g := by
  obtain ⟨η,c,_,_,hg⟩ := h
  rw [funext hg]
  exact Measurable.ite (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)
    measurable_const measurable_const

theorem Simple.bound (h : Simple R e g) (y : ℝ) : |g y| ≤ 4*e := by
  obtain ⟨_,c,_,hc,hg⟩ := h
  rw [hg]
  split
  · rw [abs_zero]; exact (abs_nonneg c).trans hc
  exact hc

def translate (R : ℝ) (g : ℝ → ℝ) (t y : ℝ) :=
  g y - if |y| < R then t else 0

theorem translate_measurable (R : ℝ) (hg : Measurable g) :
    Measurable (Function.uncurry (translate R g)) := by
  exact (hg.comp measurable_snd).sub (Measurable.ite
    (measurableSet_lt (continuous_abs.measurable.comp measurable_snd) measurable_const)
    measurable_fst measurable_const)

theorem translate_turn (R t y : ℝ) (g : ℝ → ℝ) :
    translate R (turn g) (-t) (-y) = -translate R g t y := by
  simp only [translate,turn,neg_neg,abs_neg]
  split <;> ring

theorem translate_bound (hg : Simple R e g) (ht : |t| ≤ e) (y : ℝ) :
    |translate R g t y| ≤ 5*e := by
  unfold translate
  refine (abs_sub _ _).trans ?_
  split
  · linarith only [hg.bound y,ht]
  rw [abs_zero]
  linarith only [hg.bound y,ht,abs_nonneg t]

def lane (R : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  {z : ℂ | |z.im| < 2*R ∧ translate R g t z.im < z.re}

theorem measurable_lane (R : ℝ) (hg : Measurable g) (t : ℝ) : MeasurableSet (lane R g t) :=
  (isOpen_lt Complex.continuous_im.abs continuous_const).measurableSet.inter
    (measurableSet_lt ((translate_measurable R hg).comp
      (measurable_const.prodMk Complex.measurable_im)) Complex.measurable_re)

def mark (g : ℝ → ℝ) (z : ℂ) := g z.im - z.re

def moving (R e : ℝ) (g : ℝ → ℝ) :=
  {z | |z.im| < R ∧ mark g z ∈ Ico (-e) e}

theorem measurable_mark (hg : Measurable g) : Measurable (mark g) :=
  (hg.comp Complex.measurable_im).sub Complex.measurable_re

theorem window_moving (hg : Simple R e g) : Sweep.Window (moving R e g) := by
  refine ⟨(isOpen_lt Complex.continuous_im.abs continuous_const).measurableSet.inter
    (measurable_mark hg.measurable measurableSet_Ico),
    isBounded_iff_forall_norm_le.mpr ⟨5*e+R,?_⟩⟩
  rintro z ⟨hy,h₁,h₂⟩
  unfold mark at h₁ h₂
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ hy.le)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,(abs_le.mp (hg.bound z.im)).1,(abs_le.mp (hg.bound z.im)).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end

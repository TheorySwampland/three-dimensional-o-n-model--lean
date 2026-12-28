module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Depth.Secant
import Mathlib.Tactic.Linarith

/-! # Rectangles in either orientation of the graph frame

The horizontal and vertical axes may be signed independently.
The entropy of each rectangle is unchanged because its sign choices
only affect the positions of the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R t u q L : ℝ} {F : Frame}

def span (F : Frame) (u v : ℝ) :=
  {z | |F.x z| < 2*F.R ∧ u < F.y z ∧ F.y z < v}

def offset (F : Frame) := match F.d with
  | .west => -F.a
  | .east => F.a

theorem x_abs (F : Frame) (z : ℂ) : |F.x z| = |z.re - offset F| := by
  unfold Frame.x offset
  cases F.d <;> simp only [along]
  rw [show -z.re - F.a = -(z.re - -F.a) by ring,abs_neg]

theorem span_window (F : Frame) (u v : ℝ) : Sweep.Window (span F u v) := by
  refine ⟨((isOpen_lt F.continuous_x.abs continuous_const).inter
    ((isOpen_lt continuous_const F.continuous_y).inter
      (isOpen_lt F.continuous_y continuous_const))).measurableSet,
    isBounded_iff_forall_norm_le.mpr ⟨2*F.R + |F.a| + (|u| + |v| + |F.b|),?_⟩⟩
  intro z hz
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [← along_abs F.d,← sub_add_cancel (along F.d z) F.a]
    exact (abs_add_le _ _).trans (add_le_add hz.1.le le_rfl)
  rw [← rise_abs F.p,← sub_add_cancel (rise F.p z) F.b]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  change |F.y z| ≤ |u| + |v|
  rw [abs_le]
  constructor <;> linarith only [hz.2.1,hz.2.2,neg_abs_le u,le_abs_self v,
    abs_nonneg u,abs_nonneg v]

theorem span_average (ht : TranslationInvariant S) (F : Frame) (u v : ℝ) :
    average S (span F u v) = stripCost S (4*F.R) (v-u) := by
  rw [transpose ht]
  cases hp : F.p with
  | north =>
    rw [← average_band ht]
    apply average_translate ht (window_band ..) (span_window ..)
      (Complex.mk (2*F.R-offset F) (-F.b))
    intro z
    simp only [span,mem_ofPred_eq,x_abs,Frame.y,hp,rise,mem_band,Complex.add_re,
      Complex.add_im,abs_lt]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]
    rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]
  | south =>
    rw [show v-u = -u - -v by ring,← average_band ht]
    apply average_translate ht (window_band ..) (span_window ..)
      (Complex.mk (2*F.R-offset F) F.b)
    intro z
    simp only [span,mem_ofPred_eq,x_abs,Frame.y,hp,rise,mem_band,Complex.add_re,
      Complex.add_im,abs_lt]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]
    rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

def reverse (F : Frame) : Frame :=
  { F with
    p := match F.p with | .north => .south | .south => .north
    b := -F.b }

theorem reverse_y (F : Frame) (z : ℂ) : (reverse F).y z = -F.y z := by
  simp only [reverse,Frame.y]
  cases F.p <;> simp only [rise] <;> ring

theorem reverse_span (F : Frame) (u v : ℝ) :
    span (reverse F) u v = span F (-v) (-u) := by
  ext z
  simp only [span,mem_ofPred_eq,reverse_y]
  have hx : (reverse F).x z = F.x z := rfl
  have hr : (reverse F).R = F.R := rfl
  rw [hx,hr]
  constructor <;> rintro ⟨h,h₁,h₂⟩ <;> refine ⟨h,?_,?_⟩ <;> linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth
end

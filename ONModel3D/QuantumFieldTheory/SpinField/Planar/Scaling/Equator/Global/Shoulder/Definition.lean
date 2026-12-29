module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord.Definition

/-! Rectangles with two short regular shoulders. The graph can be arbitrary
between them. A choice of cut records the actual assignment of points
on the graph to the lower or upper buffer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

def box (c : ℂ) (w H : ℝ) : Set ℂ :=
  {z | |z.re - c.re| < w ∧ |z.im - c.im| < H}

theorem window_box (c : ℂ) (w H : ℝ) : Sweep.Window (box c w H) := by
  refine ⟨(isOpen_lt (Complex.continuous_re.sub continuous_const).abs
    continuous_const).measurableSet.inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs
      continuous_const).measurableSet, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨w + H + ‖c‖, ?_⟩
  intro z hz
  refine (norm_le_norm_sub_add z c).trans (add_le_add ?_ le_rfl)
  exact (Complex.norm_le_abs_re_add_abs_im (z-c)).trans (add_le_add hz.1.le hz.2.le)

structure Cut (f : ℝ → ℝ) (A : Set ℂ) : Prop where
  measurable : MeasurableSet A
  below : ∀ z : ℂ, z.im < f z.re → z ∈ A
  above : ∀ z ∈ A, z.im ≤ f z.re

inductive Form
  | affine
  | curved

def Regular (m : Form) (K L d : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  match m with
  | .affine => ∃ p : ℝ, |p| ≤ K ∧ ∀ t ∈ Icc (-d) d, f (x+t) = f x + p*t
  | .curved => ∃ p : ℝ → ℝ, Chord.Control (fun t => f (x+t)) p d K L

structure Frame (m : Form) (K τ : ℝ) (c : ℂ) (w L : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < L
  width : 8*τ*L ≤ w
  length : w ≤ L
  height : ∀ x : ℝ, |x - c.re| ≤ w + τ*L → |f x - c.im| ≤ L
  left : Regular m K L (τ*L) f (c.re - w)
  right : Regular m K L (τ*L) f (c.re + w)

structure Test (τ p : ℝ) (c : ℂ) (w L : ℝ) (f : ℝ → ℝ) (X : Set ℂ) : Prop where
  window : Sweep.Window X
  thin : ∀ z ∈ X, |z.re - c.re| ≤ w - 2*τ*L ∧ |z.im - f z.re| ≤ p*L

def Estimate (S : Finset Sweep.Site → ℝ) (m : Form) (α : ℝ) : Prop :=
  ∀ K τ : ℝ, 0 ≤ K → τ ∈ Ioc (0:ℝ) (1/32) →
  ∃ p₀ C : ℝ, 0 < p₀ ∧ 0 ≤ C ∧
    ∀ {c : ℂ} {w L p : ℝ} {f : ℝ → ℝ} {A X : Set ℂ},
    p ∈ Ioc (0:ℝ) p₀ → Frame m K τ c w L f → Cut f A → Test τ p c w L f X →
      fee S (box c w (2*L)) X A ≤ C*p^α

def Tip (S : Finset Sweep.Site → ℝ) (m : Form) (α : ℝ) : Prop :=
  ∀ K τ : ℝ, 0 ≤ K → τ ∈ Ioc (0:ℝ) (1/32) →
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧
    ∀ {x L ε : ℝ} {f : ℝ → ℝ} {A X : Set ℂ},
    0 < L → ε ∈ Ioc (0:ℝ) ε₀ → Regular m K L (τ*L) f x → Cut f A →
    Sweep.Window X → X ⊆ box ⟨x,f x⟩ (2*ε*L) (2*ε*L) →
      fee S (box ⟨x,f x⟩ (τ*L) (τ*L)) X A ≤ C*ε^α

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end

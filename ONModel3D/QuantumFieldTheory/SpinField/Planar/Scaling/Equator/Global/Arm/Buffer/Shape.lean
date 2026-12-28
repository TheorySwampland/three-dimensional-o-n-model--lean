module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer.Weak

/-! The parts of the wings left out by the cut do not depend on
the arm lengths once each extends at least to the cut. A common
exterior region above and below the strip serves both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot

variable {r v w l : ℝ}

def outer (r : ℝ) := strip (2*r) (-(2*r)) (2*r) \ strip r (-(2*r)) (2*r)

theorem window_outer (r : ℝ) : Sweep.Window (outer r) :=
  (window_strip ..).sdiff (window_strip ..)

theorem apart_outer {A : Set ℂ} (h : ∀ z ∈ A, |z.im| < r) : Disjoint A (outer r) := by
  refine disjoint_left.mpr fun z hz he => he.2 ?_
  exact ⟨h z hz,he.1.2⟩

theorem front_mono (hr : 0 < r) (hv : v ≤ w) : front r v ⊆ front r w := by
  rintro z ⟨hz,hd⟩
  exact ⟨tube_mono (neg_le_neg (mul_le_mul_of_nonneg_right hv hr.le)) le_rfl r hz,hd⟩

theorem back_mono (hr : 0 < r) (hv : v ≤ w) : back r v ⊆ back r w := by
  rintro z ⟨hz,hd⟩
  exact ⟨tube_mono le_rfl (mul_le_mul_of_nonneg_right hv hr.le) r hz,hd⟩

theorem first_eq (hr : 0 < r) (hv : l ≤ v) : Slot.first r v l = Slot.first r l l := by
  ext z
  constructor
  · intro hz
    have hh := first_geometry hz
    refine ⟨⟨⟨hh.1,?_,hz.1.1.2.2⟩,hz.1.2⟩,fun ht => hz.2 ⟨hz.1,ht.2⟩⟩
    linarith only [hh.2.1,chord_pos hh.1]
  intro hz
  exact ⟨front_mono hr hv hz.1,fun ht => hz.2 ⟨hz.1,ht.2⟩⟩

theorem last_eq (hr : 0 < r) (hw : l ≤ w) : Slot.last r w l = Slot.last r l l := by
  ext z
  constructor
  · intro hz
    have hh := last_geometry hz
    refine ⟨⟨⟨hh.1,hz.1.1.2.1,?_⟩,hz.1.2⟩,fun ht => hz.2 ⟨hz.1,ht.2⟩⟩
    linarith only [hh.2.1,chord_pos hh.1]
  intro hz
  exact ⟨back_mono hr hw hz.1,fun ht => hz.2 ⟨hz.1,ht.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Straight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Move

/-! # A right-angle seam inside a window of aspect ratio two

The lower wall belongs to the exterior and the upper wall to the
window. The same convention is used on the right and left edges.
The end squares are measured only on the two retained pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

def base (r : ℝ) := {z : ℂ | 0 ≤ z.re ∧ z.re < r ∧ -2*r < z.im ∧ z.im ≤ 0}
def square (r : ℝ) := {z : ℂ | -r < z.re ∧ z.re < 0 ∧ -r < z.im ∧ z.im < 0}

def inner (r s : ℝ) := base r ∩ {z : ℂ | z.re ≤ r/2 - s/4 ∧ -3*r/2 + s/4 ≤ z.im}
def outer (r s : ℝ) := base r ∩ {z : ℂ | r/2 + s/4 ≤ z.re ∨ z.im ≤ -3*r/2 - s/4}
def slit (r s : ℝ) := base r \ (inner r s ∪ outer r s)

def left (r s : ℝ) := {z : ℂ | |z.im + 3*r/2| < 2*s ∧ z.re < 2*s}
def upper (r s : ℝ) := {z : ℂ | |z.re - r/2| < 2*s ∧ -2*s < z.im}
def record (r s : ℝ) := (base r \ slit r s) ∩ (left r s ∪ upper r s)

def tip (r s : ℝ) := slit r s ∩ {z : ℂ | z.re < s ∨ -s < z.im}
def trunk (r s : ℝ) := slit r s \ tip r s

def cost (S : Finset Sweep.Site → ℝ) (W E P : Set ℂ) :=
  average S W - average S (W \ E) + (average S ((W \ E) ∪ P) - average S (W ∪ P))

theorem record_subset (r s : ℝ) : record r s ⊆ base r := fun _ hz => hz.1.1

theorem window_base (r : ℝ) : Sweep.Window (base r) := by
  refine ⟨(isClosed_le continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
      (isClosed_le Complex.continuous_im continuous_const).measurableSet)),?_⟩
  refine (window_room r (3*r)).bounded.subset ?_
  rintro z ⟨hx,hy,hz,hw⟩
  exact ⟨by rwa [abs_of_nonneg hx],abs_lt.mpr
    ⟨by linarith only [hz,hx,hy],by linarith only [hw,hx,hy]⟩⟩

theorem window_square (r : ℝ) : Sweep.Window (square r) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
      (isOpen_lt Complex.continuous_im continuous_const).measurableSet)),?_⟩
  refine (window_room r r).bounded.subset ?_
  rintro z ⟨hx,hy,hz,hw⟩
  exact ⟨abs_lt.mpr ⟨hx,hy.trans (by linarith only [hx,hy])⟩,
    abs_lt.mpr ⟨hz,hw.trans (by linarith only [hz,hw])⟩⟩

theorem window_inner (r s : ℝ) : Sweep.Window (inner r s) :=
  ⟨(window_base r).measurable.inter
    ((isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
      (isClosed_le continuous_const Complex.continuous_im).measurableSet),
    (window_base r).bounded.subset Set.inter_subset_left⟩

theorem window_outer (r s : ℝ) : Sweep.Window (outer r s) :=
  ⟨(window_base r).measurable.inter
    ((isClosed_le continuous_const Complex.continuous_re).measurableSet.union
      (isClosed_le Complex.continuous_im continuous_const).measurableSet),
    (window_base r).bounded.subset Set.inter_subset_left⟩

theorem window_slit (r s : ℝ) : Sweep.Window (slit r s) :=
  (window_base r).sdiff ((window_inner r s).union (window_outer r s))

theorem window_record (r s : ℝ) : Sweep.Window (record r s) :=
  ⟨((window_base r).sdiff (window_slit r s)).measurable.inter
    (((isOpen_lt (Complex.continuous_im.add continuous_const).abs continuous_const).measurableSet.inter
      (isOpen_lt Complex.continuous_re continuous_const).measurableSet).union
      ((isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).measurableSet.inter
      (isOpen_lt continuous_const Complex.continuous_im).measurableSet)),
    (window_base r).bounded.subset (record_subset r s)⟩

theorem window_tip (r s : ℝ) : Sweep.Window (tip r s) :=
  ⟨(window_slit r s).measurable.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.union
      (isOpen_lt continuous_const Complex.continuous_im).measurableSet),
    (window_slit r s).bounded.subset Set.inter_subset_left⟩

theorem window_trunk (r s : ℝ) : Sweep.Window (trunk r s) :=
  (window_slit r s).sdiff (window_tip r s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening
end

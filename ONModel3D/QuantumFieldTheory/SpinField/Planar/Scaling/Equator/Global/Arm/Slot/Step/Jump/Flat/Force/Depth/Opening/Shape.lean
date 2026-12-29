module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Shape

/-! The slit turns half a radius below the moving tip of the long
rectangle. The two endpoint patches retain their original size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

def inner (M r s : ℝ) := base M r ∩ {z : ℂ | z.re ≤ r/2 - s/4 ∧ -(M+1/2)*r + s/4 ≤ z.im}
def outer (M r s : ℝ) := base M r ∩ {z : ℂ | r/2 + s/4 ≤ z.re ∨ z.im ≤ -(M+1/2)*r - s/4}
def slit (M r s : ℝ) := base M r \ (inner M r s ∪ outer M r s)

def left (M r s : ℝ) := {z : ℂ | |z.im + (M+1/2)*r| < 2*s ∧ z.re < 2*s}
def upper (r s : ℝ) := {z : ℂ | |z.re - r/2| < 2*s ∧ -2*s < z.im}
def record (M r s : ℝ) := (base M r \ slit M r s) ∩ (left M r s ∪ upper r s)

def tip (M r s : ℝ) := slit M r s ∩ {z : ℂ | z.re < s ∨ -s < z.im}
def trunk (M r s : ℝ) := slit M r s \ tip M r s

theorem record_subset (M r s : ℝ) : record M r s ⊆ base M r := fun _ hz => hz.1.1

theorem window_inner (M r s : ℝ) : Sweep.Window (inner M r s) :=
  ⟨(window_base M r).measurable.inter
    ((isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
      (isClosed_le continuous_const Complex.continuous_im).measurableSet),
    (window_base M r).bounded.subset Set.inter_subset_left⟩

theorem window_outer (M r s : ℝ) : Sweep.Window (outer M r s) :=
  ⟨(window_base M r).measurable.inter
    ((isClosed_le continuous_const Complex.continuous_re).measurableSet.union
      (isClosed_le Complex.continuous_im continuous_const).measurableSet),
    (window_base M r).bounded.subset Set.inter_subset_left⟩

theorem window_slit (M r s : ℝ) : Sweep.Window (slit M r s) :=
  (window_base M r).sdiff ((window_inner M r s).union (window_outer M r s))

theorem window_record (M r s : ℝ) : Sweep.Window (record M r s) :=
  ⟨((window_base M r).sdiff (window_slit M r s)).measurable.inter
    (((isOpen_lt (Complex.continuous_im.add continuous_const).abs continuous_const).measurableSet.inter
      (isOpen_lt Complex.continuous_re continuous_const).measurableSet).union
      ((isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).measurableSet.inter
      (isOpen_lt continuous_const Complex.continuous_im).measurableSet)),
    (window_base M r).bounded.subset (record_subset M r s)⟩

theorem window_tip (M r s : ℝ) : Sweep.Window (tip M r s) :=
  ⟨(window_slit M r s).measurable.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.union
      (isOpen_lt continuous_const Complex.continuous_im).measurableSet),
    (window_slit M r s).bounded.subset Set.inter_subset_left⟩

theorem window_trunk (M r s : ℝ) : Sweep.Window (trunk M r s) :=
  (window_slit M r s).sdiff (window_tip M r s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening
end

module

public import UniqueCFT.Entropy.TubeCost
public import UniqueCFT.Entropy.SweepExterior
public import UniqueCFT.Entropy.Strip.Rate
import Mathlib.Tactic.Linarith

/-! # Separated windows for a straight contact

First remove the tips of the two wings. Independently open a slot in
the conditioning disk. Both operations are on physical positions before
sampling, with a shared rotation and displacement for every window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

def D (r : ℝ) := tube r 0 0

def front (r v : ℝ) := tube r (-(v*r)) 0 \ D r
def back (r w : ℝ) := tube r 0 (w*r) \ D r

def left (r v l : ℝ) := front r v ∩ {z : ℂ | z.re ≤ -(l*r)}
def right (r w l : ℝ) := back r w ∩ {z : ℂ | l*r ≤ z.re}

def K (r ε : ℝ) := D r ∩ {z : ℂ | z.re ≤ -(ε*r)}
def L (r ε : ℝ) := D r ∩ {z : ℂ | ε*r ≤ z.re}

def A (r v l ε : ℝ) := K r ε ∪ left r v l
def B (r w l ε : ℝ) := L r ε ∪ right r w l

theorem window_D (r : ℝ) : Sweep.Window (D r) := window_tube ..

theorem window_front (r v : ℝ) : Sweep.Window (front r v) :=
  (window_tube ..).sdiff (window_D _)

theorem window_back (r w : ℝ) : Sweep.Window (back r w) :=
  (window_tube ..).sdiff (window_D _)

theorem window_left (r v l : ℝ) : Sweep.Window (left r v l) :=
  ⟨(window_front r v).measurable.inter
    (measurableSet_le Complex.continuous_re.measurable measurable_const),
    (window_front r v).bounded.subset inter_subset_left⟩

theorem window_right (r w l : ℝ) : Sweep.Window (right r w l) :=
  ⟨(window_back r w).measurable.inter
    (measurableSet_le measurable_const Complex.continuous_re.measurable),
    (window_back r w).bounded.subset inter_subset_left⟩

theorem window_K (r ε : ℝ) : Sweep.Window (K r ε) :=
  ⟨(window_D r).measurable.inter
    (measurableSet_le Complex.continuous_re.measurable measurable_const),
    (window_D r).bounded.subset inter_subset_left⟩

theorem window_L (r ε : ℝ) : Sweep.Window (L r ε) :=
  ⟨(window_D r).measurable.inter
    (measurableSet_le measurable_const Complex.continuous_re.measurable),
    (window_D r).bounded.subset inter_subset_left⟩

theorem window_A (r v l ε : ℝ) : Sweep.Window (A r v l ε) :=
  (window_K r ε).union (window_left r v l)

theorem window_B (r w l ε : ℝ) : Sweep.Window (B r w l ε) :=
  (window_L r ε).union (window_right r w l)

theorem left_re (hr : 0 < r) (hl : ε ≤ l) (hz : z ∈ A r v l ε) :
    z.re ≤ -(ε*r) :=
  hz.elim (fun h => h.2) (fun h => le_trans h.2 (neg_le_neg (mul_le_mul_of_nonneg_right hl hr.le)))

theorem right_re (hr : 0 < r) (hl : ε ≤ l) (hz : z ∈ B r w l ε) :
    ε*r ≤ z.re :=
  hz.elim (fun h => h.2) (fun h => le_trans (mul_le_mul_of_nonneg_right hl hr.le) h.2)

theorem nonneg_B (hr : 0 < r) (he : 0 < ε) (hl : ε ≤ l) (hz : z ∈ B r w l ε) :
    0 ≤ z.re := (mul_pos he hr).le.trans (right_re hr hl hz)

theorem bound_A (hr : 0 < r) (hv : 0 ≤ v) (hl : ε ≤ l) (hz : z ∈ A r v l ε) :
    -((v+1)*r) ≤ z.re ∧ z.re ≤ -(ε*r) ∧ |z.im| ≤ r := by
  have hm : z ∈ tube r (-(v*r)) 0 :=
    hz.elim (fun h => tube_mono (neg_nonpos.mpr (mul_nonneg hv hr.le)) le_rfl r h.1)
      (fun h => h.1.1)
  exact ⟨by linarith only [hm.2.1,chord_le hm.1],left_re hr hl hz,hm.1.le⟩

theorem bound_B (hr : 0 < r) (hw : 0 ≤ w) (hl : ε ≤ l) (hz : z ∈ B r w l ε) :
    ε*r ≤ z.re ∧ z.re ≤ (w+1)*r ∧ |z.im| ≤ r := by
  have hm : z ∈ tube r 0 (w*r) :=
    hz.elim (fun h => tube_mono le_rfl (mul_nonneg hw hr.le) r h.1) (fun h => h.1.1)
  exact ⟨right_re hr hl hz,by linarith only [hm.2.2,chord_le hm.1],hm.1.le⟩

theorem apart (hr : 0 < r) (he : 0 < ε) (hl : ε ≤ l) :
    Disjoint (A r v l ε) (B r w l ε) := by
  intro P hP hQ z hz
  have h₁ := left_re hr hl (hP hz)
  have h₂ := right_re hr hl (hQ hz)
  exact (not_le_of_gt (mul_pos he hr) (by linarith))

theorem apart_wings (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Disjoint (front r v) (back r w) := by
  refine Set.disjoint_left.mpr fun z h₁ h₂ => h₁.2 ?_
  rw [D,← tube_inter (neg_nonpos.mpr (mul_nonneg hv hr.le)) (mul_nonneg hw hr.le)]
  exact ⟨h₁.1,h₂.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot
end

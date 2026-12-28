module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Boundary
import Mathlib.Tactic.Linarith

/-! # Weak monotonicity at a root with two unbounded conditions

Apply the exterior entropy inequality to the root and two
finite disjoint conditions first. The simultaneous cutoffs can
then be removed before averaging over the orientation. -/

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

open TwoSided (observed observed_ne mem_observed tendsto_lower lower condition)

theorem finite (he : ExteriorMonotone S) {P Q : Finset Sweep.Site}
    (hp : 0 ∉ P) (hq : 0 ∉ Q) (hd : Disjoint P Q) :
    0 ≤ UniqueCFT.Entropy.increment S 0 P + UniqueCFT.Entropy.increment S 0 Q := by
  have ht := he {0} P {0} (insert 0 Q) (Finset.Subset.refl _)
    (by simp) (by grind [Finset.disjoint_left])
  have hh : insert 0 Q \ ({0} : Finset Sweep.Site) = Q := by ext i; grind
  rw [hh,Finset.singleton_union] at ht
  unfold UniqueCFT.Entropy.increment
  linarith only [ht]

theorem opposite (hs : StripEntropy S b) (he : ExteriorMonotone S)
    {U V : Set Sweep.Site} (hd : Disjoint U V) : 0 ≤ lower S U + lower S V := by
  refine ge_of_tendsto ((tendsto_lower hs.submod hs.site U).add
    (tendsto_lower hs.submod hs.site V)) ?_
  refine .of_forall fun W => finite he (observed_ne U W) (observed_ne V W) ?_
  exact Finset.disjoint_left.mpr fun i hi hj =>
    disjoint_left.mp hd ((mem_observed U W i).mp hi).2 ((mem_observed V W i).mp hj).2

theorem weak (hs : StripEntropy S b) (he : ExteriorMonotone S)
    {A B : Set ℂ} (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B)
    (z : ℂ) : 0 ≤ TwoSided.inside S A z + TwoSided.inside S B z := by
  rw [TwoSided.inside,TwoSided.inside,← integral_add
    (TwoSided.integrable_lower hs.site ha z) (TwoSided.integrable_lower hs.site hb z)]
  refine integral_nonneg fun a => opposite hs he
    (U := condition A z a) (V := condition B z a) ?_
  exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp hd hi hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end

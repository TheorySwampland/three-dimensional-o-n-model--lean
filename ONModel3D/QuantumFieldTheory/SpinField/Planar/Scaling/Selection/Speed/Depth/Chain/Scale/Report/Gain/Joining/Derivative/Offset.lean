module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast

/-! Remove the root-independent part of a local test by replacing its root letter. A common floor controls the cost uniformly in the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open LocalTest (condition condition_twice)
open Probe (replace restore replace_spec replace_eq replace_sub replace_bound replace_expand)

def offset (a : A) (S : Finset Site) (f : (↥S → A) → ℝ) :=
  f - (f ∘ restore a S) ∘ project (erase_subset 0 S)

theorem offset_expand (hκ : 0 < κ) (hp : Lower p κ) (a : A)
    (S : Finset Site) (f : (↥S → A) → ℝ) :
    (Hilbert.tests p).expand S (offset a S f) =
      (Hilbert.tests p).expand S f - replace a ((Hilbert.tests p).expand S f) := by
  rw [offset,← (Hilbert.tests p).expand_sub,replace_expand hκ hp,
    (Hilbert.tests p).expand_refine (erase_subset 0 S)]

theorem offset_bound (hκ : 0 < κ) (hp : Lower p κ) (a : A) (X : Hilbert p) :
    ‖X - replace a X‖ ≤ (1+(Real.sqrt κ)⁻¹)*‖difference p 0 X‖ := by
  have he : replace a (condition p 0 X) = condition p 0 X :=
    replace_eq hκ hp a (condition_twice 0 X) rfl
  have hh : X - replace a X = difference p 0 X - replace a (difference p 0 X) := by
    change X - replace a X = X - condition p 0 X - replace a (X - condition p 0 X)
    rw [replace_sub hκ hp,he,sub_sub_sub_cancel_right]
  rw [hh,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    ((le_inv_mul_iff₀ (Real.sqrt_pos.mpr hκ)).mpr (replace_bound hκ hp _ _)))

theorem offset_difference (hκ : 0 < κ) (hp : Lower p κ) (a : A)
    (S : Finset Site) (f : (↥S → A) → ℝ) :
    difference p 0 ((Hilbert.tests p).expand S (offset a S f)) =
      difference p 0 ((Hilbert.tests p).expand S f) := by
  rw [offset_expand hκ hp,map_sub]
  have he : difference p 0 (replace a ((Hilbert.tests p).expand S f)) = 0 :=
    sub_eq_zero.mpr (replace_spec hκ hp _ _).1.symm
  rw [he,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end

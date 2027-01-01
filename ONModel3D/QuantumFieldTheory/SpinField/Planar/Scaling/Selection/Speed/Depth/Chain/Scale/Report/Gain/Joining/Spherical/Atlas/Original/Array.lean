module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Bare

/-! The reference chart contains a legal collection of the
shortened inputs. Their unshortened counterparts have the very
same centers, so the agreement of the reference laws applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original

open Network.Flow.Slot (Local)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)
    (s : Resolution) (m : ℕ) (S : Finset (Fin (s.count m)))

local notation "K" => normalizedKernel Q

variable {τ : ℝ} (g : ∀ i : S, Guard s m i.val τ X.F.protect)
    (y : S → Local X.F u)
open Placement (stack)
open Mark (word)

def flatten (S : Finset (Fin (s.count m))) (v : S → Family) : Family :=
  stack (v ∘ S.equivFin.symm)

theorem word_flatten (v : S → Family) :
    Mark.word ℝ (flatten s m S v) = ∏ i, Mark.word ℝ (v i) := by
  rw [flatten,word_stack]
  exact S.equivFin.symm.prod_comp (fun i => Mark.word ℝ (v i))

theorem cost_flatten (v : S → Family) :
    X.F.cost^(flatten s m S v).1 = ∏ i, X.F.cost^(v i).1 := by
  rw [flatten,cost_stack]
  exact S.equivFin.symm.prod_comp (fun i => X.F.cost^(v i).1)

def shortened := flatten s m S (fun i => (g i).transfer (y i).val)
def fixed := flatten s m S (fun i => original s m i (y i).val)

theorem measurable_shortened : Measurable (shortened X s m S g) := by
  apply (Placement.measurable_stack S.card).comp
  exact measurable_pi_iff.mpr fun j => (g (S.equivFin.symm j)).measurable_transfer.comp
    (measurable_subtypeVal.comp (measurable_pi_apply _))

theorem plain_shortened : Plain (shortened X s m S g y) :=
  Initial.Window.stack_plain _ fun j => (g (S.equivFin.symm j)).plain _

theorem legal_shortened (hy : ∀ i, Plain (y i).val) :
    Legal X.F.protect X.F.ratio.val (shortened X s m S g y).2 := by
  refine legal_stack (fun j => (g (S.equivFin.symm j)).legal X.h.fit X.h.upper _ (hy _)) ?_
  intro j k hj
  exact (g (S.equivFin.symm j)).free (g (S.equivFin.symm k)) X.h.fit X.h.upper _ _
    (Subtype.val_injective.ne (S.equivFin.symm.injective.ne hj))

include g in
theorem fixed_inside (hy : ∀ i, Plain (y i).val) :
    Mark.Interior (fixed X s m S y) := by
  have hl := legal_shortened X s m S g y hy
  refine restore ?_ (Mark.plain_interior X.h.fit hl (plain_shortened X s m S g y)) ?_
  · rw [fixed,shortened,flatten,flatten,erase_stack,erase_stack]
    exact congrArg stack (funext fun j => (g (S.equivFin.symm j)).erase_transfer _)
  exact Initial.Window.stack_plain _ fun _ _ => rfl

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end

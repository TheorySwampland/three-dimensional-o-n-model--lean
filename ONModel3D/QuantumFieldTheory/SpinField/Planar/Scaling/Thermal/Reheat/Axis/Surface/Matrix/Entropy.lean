module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Bridge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Invariance
import ONModel3D.StatisticalMechanics.Stiffness.Markov.Side
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Each fixed temperature has its own thermodynamic strip entropy.
The one-site bound is shared by all rows in the temperature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open UniqueCFT.Entropy
open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (layer place invariant)
open Stiffness.Markov (mirror_preserving)

abbrev entropy (β : Length.Band) := Equator.Plane.entropy (XY.freeState β)

variable (β : Length.Band)

theorem partition : Equator.Window.Pulse.Tube.Box (entropy β) layer (record β) :=
  ⟨Filter.tendsto_atTop.mpr Equator.Plane.Limit.eventually_layer,
    .of_forall (record_law β),Bridge.empty_limit β⟩

theorem entropy_translation : TranslationInvariant (entropy β) := by
  intro v A
  rw [show A.image (fun x => x + v) = A.map (Equiv.addRight v).toEmbedding from
    (Finset.map_eq_image (Equiv.addRight v).toEmbedding A).symm]
  refine invariant _ (Plane.shift_preserves β (place v)) (fun σ x => congrArg σ ?_) A
  funext i
  fin_cases i <;> simp [place,add_comm]

theorem entropy_reflection : Sweep.Inner.FlipInvariant (entropy β) := by
  intro A
  refine invariant _ (mirror_preserving (Plane.positive β) (Plane.phase β) 2 0) ?_ A
  intro σ x
  change σ (Function.update (place x) 2 (2*0 - place x 2)) = _
  apply congrArg σ
  funext i
  fin_cases i <;> simp [place,Sweep.Inner.horizontalFlip,Function.update]

def siteBound := Equator.Plane.Tail.quota betaChi {0} 0

theorem siteBound_nonneg : 0 ≤ siteBound := Equator.Plane.Tail.quota_nonneg ..

theorem singleton : entropy β {0} ≤ siteBound := by
  refine ((Equator.Plane.Tail.free (XY.freeState_free (Plane.positive β).le)).total {0}).trans ?_
  unfold siteBound Equator.Plane.Tail.quota Equator.Plane.Weight.factor
  have hβ := Plane.positive β
  have hle := β.property.2
  rw [abs_of_pos hβ,abs_of_pos (hβ.trans_le hle)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num)) (by positivity)) (by positivity)

theorem strip : Sweep.StripEntropy (entropy β) siteBound := by
  have h := (partition β).entropy (entropy_translation β)
  exact { h with site := fun i A => (h.site i A).trans (singleton β) }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end

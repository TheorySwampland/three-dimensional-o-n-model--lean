module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Transition

/-! The common lattice transition intertwines every representation
of the one-step conditional law. Its first iterate belongs to the
observed zero plane, even for an arbitrary initial square-integrable
state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open CenterPlane (observed_le)
open Stiffness.Markov (reindex reindex_symm)
open Positive.Transfer (plane atPlane preserving)
open Positive.Cross (Space image backward)
open Positive.Cross.Plane (State embed heat shift)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : H →L[ℝ] H}

theorem transition_image (A : Positive.Transfer.Plane L) (x : H) :
    transition (image A x) = image A (L x) := by
  have hx : ⇑(image A x) =ᵐ[vacuum] A.value x := MemLp.coeFn_toLp _
  have h := (transition_plane (image A x)).symm.trans ((condExp_congr_ae hx).trans (A.step x))
  apply Lp.ext
  refine EventuallyEq.trans ?_ (MemLp.coeFn_toLp (A.mem (L x))).symm
  filter_upwards [(backward 1).quasiMeasurePreserving.ae h] with σ hσ
  let y := transition (image A x)
  have he := reindex_symm (Positive.Transfer.move 1).symm σ
  exact (congrArg (⇑y) he).symm.trans (hσ.trans (congrArg (A.value (L x)) he))

theorem transition_image_pow (A : Positive.Transfer.Plane L) (x : H) (k : ℕ) :
    (transition^k) (image A x) = image A ((L^k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ']
    exact (congrArg transition ih).trans (transition_image A _)

theorem transition_embed (x : State) : transition (embed x) = embed (heat x) := rfl

theorem transition_embed_pow (x : State) (k : ℕ) :
    (transition^k) (embed x) = embed ((heat^k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ']
    exact (congrArg transition ih).trans (transition_embed _)

theorem transition_range (x : Space) : ∃ y : State, transition x = embed y :=
  ⟨condExpL2 ℝ ℝ (observed_le 2 (plane 0)) (shift x),rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

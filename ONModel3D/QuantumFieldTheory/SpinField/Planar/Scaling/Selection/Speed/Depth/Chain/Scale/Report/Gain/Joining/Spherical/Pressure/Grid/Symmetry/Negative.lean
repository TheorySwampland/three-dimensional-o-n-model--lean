module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift

/-! On terminal graph classes the internal sign acts by an algebra
endomorphism. Hence it may be applied after changing a representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Symmetry

open Network Network.Flow Finset
open Letter.Period.Magnetic (N)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project reprice)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F}

set_option maxHeartbeats 540000

open Mark (negative)
open Mark.Orbit (polarity)
open Spherical.Projection.Polarity (neg)

open Pressure.Convolution (Space kernel combine project_product)
open Spherical.Projection.Polarity (neg_raw)
open Spherical.Projection.Registration (vacuum)

theorem polarity_eq {g f : Graph} (he : inventory g = inventory f) :
    polarity negative g.word = polarity negative f.word := by
  obtain ⟨e,hw⟩ := Convolution.reorder_of_inventory he
  have h (i) : g.word.2 i = f.word.2 (e i) := congrArg Prod.fst (hw i)
  unfold polarity
  rw [← Equiv.prod_comp e]
  simp only [h]

variable (M) (r : ℝ)

theorem kernel_neg {z : N Graph} (hz : z ∈ kernel M r) : neg z ∈ kernel M r := by
  intro T hT
  obtain ⟨S,hS⟩ := Convolution.pull_neg T
  change ∀ x, N.eval _ (neg x) T = N.eval _ x S at hS
  rw [hS]
  refine hz S fun g f he => ?_
  rw [← hS,← hS,neg_raw,neg_raw,map_smul,map_smul,_root_.smul_apply,
    _root_.smul_apply,hT g f he,polarity_eq he]

def linearSign : Space M r →ₗ[ℝ] Space M r :=
  (kernel M r).liftQ ((project M r).comp neg.toLinearMap)
    (fun _ h => (Submodule.Quotient.mk_eq_zero _).mpr (kernel_neg M r h))

theorem linearSign_project (x : N Graph) :
    linearSign M r (project M r x) = project M r (neg x) := rfl

theorem neg_product (x y : N Graph) :
    neg (combine M r x y) = combine M r (neg x) (neg y) := by
  unfold Pressure.Convolution.combine
  rw [Convolution.neg_collect]
  exact congrArg (M.collect r Bool) (funext fun i => by cases i <;> rfl)

def sign : Space M r →ₐ[ℝ] Space M r := by
  refine AlgHom.ofLinearMap (linearSign M r) ?_ ?_
  · rw [← Convolution.project_unit M r,linearSign_project,neg_raw]
    have hz : polarity negative vacuum.word = 1 := by
      have : IsEmpty (Fin vacuum.word.1) := inferInstanceAs (IsEmpty (Fin 0))
      unfold polarity
      exact prod_of_isEmpty _
    rw [hz,one_smul]
  intro x y
  obtain ⟨x,rfl⟩ := Convolution.surjective M r x
  obtain ⟨y,rfl⟩ := Convolution.surjective M r y
  rw [← project_product,linearSign_project,neg_product,linearSign_project,linearSign_project,
    project_product]

theorem sign_project (x : N Graph) :
    sign M r (project M r x) = project M r (neg x) := rfl

theorem sign_lift {s : ℝ} (hs : 0 < s) (x : N Graph) :
    sign M r (lift M hs r x) = lift M hs r (neg x) := by
  change project M r (neg (reprice M hs r x)) = project M r (reprice M hs r (neg x))
  rw [Convolution.neg_reprice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Symmetry
end

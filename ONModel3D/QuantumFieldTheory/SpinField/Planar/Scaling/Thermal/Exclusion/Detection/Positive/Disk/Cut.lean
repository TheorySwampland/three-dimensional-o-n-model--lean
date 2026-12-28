module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lift.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lift.Rank

/-! Realization of a local square algebra on the original magnetic
plane. The DLR matrix elements select the adjoint vacuum leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Cross.Plane (State heat rep value)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)

def anchor (h : ℕ) : Exterior h :=
  ⟨⟨fun σ => |(reference h).choose.val σ|,(reference h).choose.val.continuous.abs⟩,
    fun _ _ he => congrArg abs ((reference h).choose.property he)⟩

theorem anchor_nonneg (h : ℕ) (σ : SpinConfiguration 2) : 0 ≤ (anchor h).val σ :=
  abs_nonneg _

theorem anchor_norm (h : ℕ) : coupling (anchor h) (anchor h) = 1 := by
  refine Eq.trans ?_ (reference h).choose_spec
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let a := (reference h).choose.val σ
  change |a| * |a| * weight h σ = a * a * weight h σ
  rw [← sq,sq_abs,sq]

variable (hh : 1 ≤ h)

include hh in
theorem exists_extension :
    ∃ B : Extension (Square.Space h) State,
      B.base.toContinuousLinearMap = attach (anchor h) ∧
      ∀ U, ProductState B.act (attach U) :=
  Extension.of_gram attach coupling (attach_inner hh) (total hh) _ (anchor_norm h)

def extension (hh : 1 ≤ h) : Extension (Square.Space h) State := (exists_extension hh).choose

theorem extension_base :
    (extension hh).base.toContinuousLinearMap = attach (anchor h) :=
  (exists_extension hh).choose_spec.1

theorem intertwines (U : Exterior h) : ProductState (extension hh).act (attach U) :=
  (exists_extension hh).choose_spec.2 U

theorem rank_one (p q : Test (Patch h)) :
    project0 (element p q) = adjoint ((extension hh).act (rankOne ℝ (lift p) (lift q))) origin := by
  refine (extension hh).adjoint_rank_one (intertwines hh) (total hh) dense fun U g => ?_
  rw [attach_lift hh,attach_lift hh]
  exact matrix hh U g p q

theorem testable : Rank.Testable rep (extension hh) true origin := by
  refine Rank.of_products _ _ _ _ Cross.Plane.measured
    (fun F _ => Cross.Plane.tests F) fun F hF p q => ?_
  rw [project_test _ _ hF,rank_one hh]
  rfl

theorem slit (T : Square.Map h) (K : Kernel (Patch h)) (hK : FiniteRank K)
    (hT : Implements K T) :
    Stiffness.Markov.given Transfer.law (plane 1) (Square.wall T) =ᵐ[vacuum]
      Transfer.atPlane 1 (value (heat (adjoint ((extension hh).act T) origin))) :=
  Rank.slit rep (extension hh) true origin hh (testable hh) T K hK hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end

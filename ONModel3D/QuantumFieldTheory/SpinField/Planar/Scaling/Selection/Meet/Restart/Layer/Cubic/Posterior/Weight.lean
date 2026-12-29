module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Posterior.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Perturbation

/-! Pointwise products, finite conditional projections and the
formal Boltzmann coefficients all respect the original cube action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)
    [Nonempty A] (hk : K.push q = q)
open Reading.Orbit renaming weight → stageWeight

theorem onTest_times (g : Γ) (f h : regular hk) :
    U.onTest hk g (times f h) = times (U.onTest hk g f) (U.onTest hk g h) := by
  refine Subtype.ext (Lp.ext ?_)
  refine (U.operator_ae g _).trans ?_
  refine ((U.preserves g).quasiMeasurePreserving.ae_eq_comp (times_ae f h)).trans ?_
  refine EventuallyEq.trans ?_ (times_ae (U.onTest hk g f) (U.onTest hk g h)).symm
  filter_upwards [U.operator_ae g f.val,U.operator_ae g h.val] with x hx hy
  exact congrArg₂ (· * ·) hx.symm hy.symm

variable {hk} (e : Estimates hk)

theorem onTest_finite (g : Γ) (n : ℕ) (f : regular hk) :
    U.onTest hk g (finite_step e (cubes.box n) f) =
      finite_step e (cubes.box n) (U.onTest hk g f) := by
  apply Subtype.ext
  change U.operator g (Reverse.stage (source hk) K q (cubes.box n) f.val) =
    Reverse.stage (source hk) K q (cubes.box n) (U.operator g f.val)
  rw [← Reading.Orbit.projection,← Reading.Orbit.projection,U.operator_step,U.operator_localize]

open Reference.Action Reference.Action.Series
variable {ι : Type} {x : Action.Series ι (regular hk)} {hx : Action.Series.term 0 x = 0}

theorem onTest_weight (g : Γ) (hi : ∀ d, U.onTest hk g (Action.Series.term d x) = Action.Series.term d x)
    (n : ℕ) (d : ι →₀ ℕ) :
    U.onTest hk g ((weight_box e x hx n).entry d) = (weight_box e x hx n).entry d := by
  let v := fun d => potential hk n (Action.Series.term d x)
  have hv : v 0 = 0 := by rw [show v 0 = potential hk n (Action.Series.term 0 x) from rfl,hx,potential_zero]
  let P := fun (_ : ι →₀ ℕ) (F : Unit → regular hk) => U.onTest hk g (F ()) = F ()
  exact boltzmann_induction e (fun _ : Unit => v) (fun _ => hv) P
    (U.onTest_unit e g) (fun _ => map_zero _)
    (fun _ _ _ h₁ h₂ => (map_add _ _ _).trans (congrArg₂ (· + ·) h₁ h₂))
    (fun _ _ f h h₁ h₂ => (U.onTest_times hk g (f ()) (h ())).trans (congrArg₂ times h₁ h₂))
    (fun _ c _ h => (map_smul _ _ _).trans (congrArg (c • ·) h))
    (fun b => (U.onTest_potential hk g n (Action.Series.term b x)).trans (congrArg (potential hk n) (hi b))) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic
end

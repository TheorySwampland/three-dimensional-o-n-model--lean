module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Law

/-! Factor the whole probability vector through compact magnetic coordinates. Complete it as a positive law on every record, including records outside the image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

structure Decoder (I A : Type) [Fintype A] where
  law : (I → ℝ) → Law A
  measurable : ∀ a, Measurable fun x => (law x).mass a

def Valid (p : A → ℝ) : Prop := (∀ a, 0 < p a) ∧ ∑ a, p a = 1

def restore (v : Law A) (p : A → ℝ) : Law A :=
  if h : Valid p then ⟨p,h.1,h.2⟩ else v

theorem restore_mass (v : Law A) (p : A → ℝ) (a : A) :
    (restore v p).mass a = if Valid p then p a else v.mass a := by
  rw [restore]
  split <;> rfl

theorem measurable_valid {p : (I → ℝ) → A → ℝ} (hp : ∀ a, Measurable fun x => p x a) :
    MeasurableSet {x | Valid (p x)} := by
  have ht : MeasurableSet {x | ∀ a, 0 < p x a} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_lt measurable_const (hp a)
  exact ht.inter (measurableSet_eq_fun (Finset.measurable_fun_sum _ (fun a _ => hp a))
    measurable_const)

def evaluation (d : Decoder I A) (g : I → SpinTest 2) : Reader A where
  law ω := d.law (values g ω)
  measurable a := (d.measurable a).comp (measurable_values _)

abbrev Index := Compact (core (1/2))

def tests (i : Index) := i.val

theorem exists_decoder (hu : Tight U) :
    ∃ d : Decoder Index A, ∀ ω, d.law (values tests ω) = U.law ω := by
  choose p hp he using fun a => Ball.factor (hu a)
  let q : (Index → ℝ) → A → ℝ := fun x a => p a x
  let v := U.law 0
  refine ⟨⟨fun x => restore v (q x),fun a => ?_⟩,fun ω => ?_⟩
  · simp only [restore_mass]
    exact Measurable.ite (measurable_valid (p := q) hp) (hp a) measurable_const
  have hx : q (values tests ω) = (U.law ω).mass := funext fun a => (congrFun (he a) ω).symm
  change restore v (q (values tests ω)) = _
  rw [hx,restore,dite_eq_left (show Valid (U.law ω).mass from ⟨(U.law ω).positive,(U.law ω).total⟩)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end

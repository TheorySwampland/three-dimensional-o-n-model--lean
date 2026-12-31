module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Fence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Marginal

/-! The projected letter of a corrected private atom has full support.
This identifies the stopped law canonically on every finite volume,
with no choice of versions for the reported posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Raw (Weight)

theorem onto (t : Balance.Track B ρ J b G) : Function.Surjective b := by
  intro y
  by_contra hn
  let w : Word B m := fun _ => y
  have h (x : U) : b x ≠ y := fun he => hn ⟨x,he⟩
  have hu := t.channel w (fun z => if z = y then (1:ℝ) else 0)
  simp only [Law.mean,Function.comp_apply,h,ite_false,mul_zero,sum_const_zero,
    mul_ite,mul_one,sum_ite_eq',mem_univ,ite_true] at hu
  exact ((ρ.kernel w).positive y).ne' hu.symm

variable (t : Balance.Track B ρ J b G) (A : Finset L.Index)
    (w : Weight L.region (L.State B U)) [IsProbabilityMeasure w.law]

def law := readout w (complete A (onto t))

theorem law_mean (f : (↥A → B) → ℝ) :
    (∫ x, f (stopped A b x.2) ∂w.law) = (law t A w).mean f :=
  readout_mean w (complete A (onto t)) f

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Factors
import Mathlib.Tactic.NormNum

/-! Set each omitted price to one on its original support. This keeps
the reference history space and the trial bounds unchanged. Only
the designated local factors enter the exponential loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics
open Real (exp)
open Experiment (PricesAt)

namespace Physical

variable {B U : Type} {m : ℕ} {L : Experiment.Layout m}
    {Z : Finset Site} {p : PricesAt B m Z} {D : Finset ↥Z} {C : ℝ}

def retain (p : PricesAt B m Z) (D : Finset ↥Z) : PricesAt B m Z where
  factor z y := if z ∈ D then 1 else p.factor z y
  bounds z y := by
    split
    · norm_num
    exact p.bounds z y

theorem split_price (y : Site → Recovery.Letter.Word B m) :
    p.value y = (∏ z ∈ D, p.factor z (y z.val)) * (retain p D).value y := by
  rw [PricesAt.value,PricesAt.value]
  have he : ∏ z : ↥Z, (retain p D).factor z (y z.val) =
      ∏ z ∈ Dᶜ, p.factor z (y z.val) := by
    rw [← prod_subset (subset_univ Dᶜ)]
    · exact prod_congr rfl fun z hz => ite_eq_right (mem_compl.mp hz)
    intro z _ hz
    exact ite_eq_left (not_not.mp (fun h => hz (mem_compl.mpr h)))
  rw [he,prod_mul_prod_compl]

variable [Fintype B] [Fintype U] [Nonempty U] {b : U → B} {k : ℕ}
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U]

theorem remove_price (hc : ∀ z ∈ D, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C)) :
    Removed ((retain p D).tilt L b k) (p.tilt L b k) D
      (fun z x => p.factor z (L.word b k x.2 z.val)) C :=
  ⟨fun z hz _ => hc z hz _, fun _ => split_price _⟩

theorem retained_uses {P : Finset L.Index}
    (hp : ∀ z : ↥Z, z ∉ D → ∀ d, ∀ h : (k,L.down k z.val d) ∈ L.nodes,
      Sum.inr ⟨(k,L.down k z.val d),h⟩ ∈ P) (η : Pattern 2 L.region) :
    Ordered.Uses P (fun x : L.State B U => ((retain p D).tilt L b k).factor (η,x)) := by
  intro x y he
  change (retain p D).value (L.word b k x) = (retain p D).value (L.word b k y)
  refine prod_congr rfl fun z _ => ?_
  by_cases hz : z ∈ D
  · simp only [retain,ite_eq_left hz]
  refine congrArg ((retain p D).factor z) (funext fun d => congrArg b ?_)
  by_cases h : (k,L.down k z.val d) ∈ L.nodes
  · rw [L.atom_eq x h,L.atom_eq y h]
    exact he _ (hp z hz d h)
  simp [Experiment.Layout.atom,h]

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

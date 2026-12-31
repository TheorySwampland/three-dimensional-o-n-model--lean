module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Independent

/-! At fixed spins, refresh a single parent while fixing all its
daughters. This produces the private atom jointly with the exact
input word, even in a larger volume with later calibrated rows. -/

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

open Balance (Image attach attach_mean)
open Layer.Sensor (parent)
open LayerBridge.Exterior (read)

attribute [local instance 2000] indexDecidable

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : ↥L.nodes}
    {η : Pattern 2 L.region}

def originalAt (ρ : Tier.Route B (Word B m)) (r : Experiment.Rows L B) (z : ↥L.nodes) :=
  ∀ i, z.val.1 = i+1 → r.rule i z.val.2 = ρ.kernel

theorem original_row (h : originalAt ρ r z) (t : Balance.Track B ρ J b G)
    (η : Pattern 2 L.region) (x : L.State B U) :
    (r.book t).kernel (.inr z) η x = J (feed b x z) := by
  rcases z with ⟨⟨_|i,y⟩,hy⟩
  · rw [feed_zero]
    rfl
  rw [feed_succ]
  change History.retarget t (r.rule i y) (L.word b i x y) = _
  rw [show r.rule i y = ρ.kernel from h i rfl,History.retarget_self]

theorem parent_mean {Q : Law (Word B m)} (h : originalAt ρ r z)
    (hp : ∀ f : Word B m → ℝ, ((r.book t).law η).mean (fun x => f (feed b x z)) = Q.mean f)
    (g : Word B m × U → ℝ) :
    ((r.book t).law η).mean (fun x => g (parent b z x)) = (attach Q J).mean g := by
  let K := r.book t
  let f (x : L.State B U) := g (parent b z x)
  have hu : ∀ x y, Growth.Earlier K (L.level (.inr z)+1) x y → f x = f y := by
    intro x y he
    exact congrArg g (Prod.ext (funext fun d => common (he (daughter L z d)
      (show L.level (daughter L z d) < L.level (.inr z)+1 by have := daughter_level z d; omega)))
      (he (.inr z) (Nat.lt_succ_self _)))
  rw [attach_mean,← hp]
  refine (Growth.mean_refresh η (i := Sum.inr z) rfl hu).trans ?_
  refine congrArg (K.law η).mean (funext fun x => ?_)
  unfold Ordered.refresh
  rw [show K.kernel (.inr z) η x = J (feed b x z) from original_row h t η x]
  refine congrArg (J (feed b x z)).mean (funext fun y => congrArg g (Prod.ext ?_ ?_))
  · funext d
    have hn : daughter L z d ≠ .inr z := by
      intro he
      have hh := daughter_level z d
      rw [he] at hh
      omega
    exact common (Function.update_of_ne hn ..)
  exact Function.update_self ..

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

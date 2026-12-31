module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Transfer

/-! Collapse the full private tape to its letters. At every parent
the projected row is the actual rule at that site, including the
correction of the last private letter. -/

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

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw

variable {η : Pattern 2 L.region}

def letter (L : Experiment.Layout m) (b : U → B) :
    ∀ i, L.letter B U i → B
  | .inl _ => id
  | .inr _ => b

def data (y : L.Index → B) (z : ↥L.nodes) : Word B m :=
  y ∘ daughter L z

def channel (H : Word B m → Law B) (r : Experiment.Rows L B) :
    ↥L.nodes → Word B m → Law B
  | ⟨(0,_),_⟩ => H
  | ⟨(i+1,z),_⟩ => r.rule i z

def kernel (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (η : Pattern 2 L.region) (y : L.Index → B) : ∀ i, Law (L.letter B U i)
  | .inl (z,d) => r.sensor z d η
  | .inr z => History.retarget t (channel ρ.kernel r z) (data y z)

def reduced (H : Word B m → Law B) (r : Experiment.Rows L B)
    (η : Pattern 2 L.region) (y : L.Index → B) : L.Index → Law B
  | .inl (z,d) => r.sensor z d η
  | .inr z => channel H r z (data y z)

theorem kernel_eq (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (η : Pattern 2 L.region) (x : L.State B U) (i : L.Index) :
    (r.book t).kernel i η x = kernel t r η (extract b x) i := by
  rcases i with ⟨z,d⟩|⟨⟨_|k,z⟩,hz⟩
  · rfl
  · change J (L.input x z) = History.retarget t ρ.kernel (feed b x ⟨(0,z),hz⟩)
    rw [History.retarget_self,feed_zero]
  change History.retarget t (r.rule k z) (L.word b k x z) =
    History.retarget t (r.rule k z) (feed b x ⟨(k+1,z),hz⟩)
  rw [feed_succ]

theorem project (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (η : Pattern 2 L.region) (f : (L.Index → B) → ℝ) :
    ((r.book t).law η).mean (f ∘ extract b) =
      ∑ y, (∏ i, (reduced ρ.kernel r η y i).mass (y i)) * f y := by
  have he : visible (letter L b) = (extract (L := L) b) := by
    funext x i
    cases i <;> rfl
  refine Eq.trans ?_ (split (letter L b) f (kernel t r η) (reduced ρ.kernel r η) ?_)
  · rw [he]
    refine sum_congr rfl fun x _ => congrArg (· * f (extract b x)) ?_
    exact prod_congr rfl fun i _ => congrArg (fun p => Law.mass p (x i)) (kernel_eq t r η x i)
  rintro y (⟨z,d⟩|z) g
  · rfl
  exact History.retarget_mean t _ _ g

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

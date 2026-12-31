module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Placed

/-! Conditional on the raw spins, each retained price can first
be averaged over its own daughter word. No replacement of the
underlying sensor laws is made. -/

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

namespace Cut

variable {η : Pattern 2 L.region} {T : Type} {I : Finset T} {F : Slice L I}

def activity (H : Word B m → Law B) (r : Experiment.Rows L B)
    (p : PricesAt B m Z) (η : Pattern 2 L.region)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (z : ↥Z) :=
  (daughterLaw H r η ⟨(k+1,z.val),hz _ z.property⟩).mean (p.factor z)

omit [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty B] in
theorem reduced (p : PricesAt B m Z) (D : Finset ↥Z) (k : ℕ)
    (x : L.State B U) :
    (retain p D).value (L.word b k x) =
      ∏ z ∈ Dᶜ, p.factor z (L.word b k x z.val) := by
  rw [PricesAt.value,← prod_subset (subset_univ Dᶜ)]
  · exact prod_congr rfl fun z hz => ite_eq_right (mem_compl.mp hz)
  intro z _ hz
  exact ite_eq_left (not_not.mp (fun h => hz (mem_compl.mpr h)))

theorem price (hl : L.Separate) (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (p : PricesAt B m Z) (D : Finset ↥Z) (η : Pattern 2 L.region)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    ((r.book t).law η).mean (fun x => (retain p D).value (L.word b k x)) =
      ∏ z ∈ Dᶜ, activity ρ.kernel r p η hz z := by
  simp only [reduced]
  let f (z : ↥Z) (x : L.State B U) := p.factor z (L.word b k x z.val)
  refine (Ordered.mean_product (K := r.book t) η Dᶜ (shadows hz).sites f
    (fun i _ => ((shadows hz).closed i).book) ?_ (fun _ _ _ _ he => prices_disjoint hl hz he)).trans ?_
  · intro z _ x y he
    refine congrArg (p.factor z) (funext fun d => congrArg b ?_)
    have hn := L.closed k z.val (hz z.val z.property) d
    rw [L.atom_eq x hn,L.atom_eq y hn]
    exact he _ ((shadows hz).covers z d hn)
  refine prod_congr rfl fun z _ => ?_
  have hu := feed_mean t r hl η ⟨(k+1,z.val),hz z.val z.property⟩ (p.factor z)
  simpa only [feed_succ,f,activity] using hu

theorem bare_price (hl : L.Separate) (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (p : PricesAt B m Z) (η : Pattern 2 L.region)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    ((r.book t).law η).mean (fun x => p.value (L.word b k x)) =
      ∏ z, activity ρ.kernel r p η hz z := by
  have he (x : L.State B U) : (retain p ∅).value (L.word b k x) = p.value (L.word b k x) := by
    rw [reduced,compl_empty,PricesAt.value]
  simpa only [he,compl_empty] using price hl t r p ∅ η hz

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

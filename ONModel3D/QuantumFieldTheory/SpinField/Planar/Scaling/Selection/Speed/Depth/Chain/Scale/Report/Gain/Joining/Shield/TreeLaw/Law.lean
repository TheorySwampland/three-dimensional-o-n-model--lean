module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Weight
import Mathlib.Tactic.NormNum

/-! The finite hypergraph formula produces its own probability law.
Keep both the erased and the original partition sums to recover
the scalar multiplying the tested law. -/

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

open Filter
open Physical.Window (region)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {W : ι → Finset Site}
    {R : ∀ i, Experiment.Rows (region L (W i)) B}
    {P₀ : (↥L.leaf → Word B m) → ℝ}

variable (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)

omit [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem onto (A : Finset L.Index) :
    Function.Surjective (A.restrict : (L.Index → B) → (↥A → B)) := by
  intro f
  refine ⟨fun i => if hi : i ∈ A then f ⟨i,hi⟩ else Classical.ofNonempty,?_⟩
  exact funext fun i => dite_eq_left i.property

def weight (P : (↥L.leaf → Word B m) → ℝ) (K : ↥L.nodes → Word B m → Law B)
    (u : (L.Index → B) → ℝ) (y : L.Index → B) :=
  P (root y) * term K y * u y

variable (K : ↥L.nodes → Word B m → Law B) {u : (L.Index → B) → ℝ}
    (hp : ∀ w, 0 < P₀ w) (hu : ∀ y, 0 < u y)

omit [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem cost_pos (y : L.Index → B) : 0 < cost p hz y :=
  prod_pos fun z _ => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (p.bounds z _).1

include hp hu in
omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem weight_pos (y : L.Index → B) : 0 < weight P₀ K u y :=
  mul_pos (mul_pos (hp _) (prod_pos fun _ _ => Law.positive ..)) (hu y)

include hp hu in
omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem value_pos : 0 < value (L := L) P₀ K u :=
  sum_pos (fun y _ => weight_pos K hp hu y) univ_nonempty

def law (A : Finset L.Index) : Law (↥A → B) :=
  table (weight P₀ K u) A.restrict (weight_pos K hp hu) (onto A)

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem law_mean (A : Finset L.Index) (f : (↥A → B) → ℝ) :
    (law K hp hu A).mean f =
      value P₀ K (fun y => u y * f (A.restrict y)) / value P₀ K u := by
  rw [law,table_mean]
  simp only [weight,value,mul_assoc]

theorem Converges.total [l.NeBot] (h : Converges ν ρ.kernel l L W R P₀ K)
    (t : Balance.Track B ρ J b G) :
    value (L := L) P₀ K (fun _ => 1) = 1 := by
  refine tendsto_nhds_unique (h.draw t (fun _ => 1)) ?_
  refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
  change 1 = ∫ σ, (((R i).book t).law (read (region L (W i)).region σ)).mean (fun _ => 1) ∂ν.toMeasure
  simp [Law.mean_const]

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

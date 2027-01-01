module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Limit

/-! Pass root moments and all calibrated rows through a fixed
geometry. The angular reading window may grow without bound.
No approximation of conditional laws on rare events is needed. -/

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
    {P₀ : (↥L.leaf → Word B m) → ℝ} {K : ↥L.nodes → Word B m → Law B}

structure Converges (ν : ProbabilityMeasure (SpinConfiguration 2))
    (H : Word B m → Law B) (l : Filter ι) (L : Experiment.Layout m) (W : ι → Finset Site)
    (R : ∀ i, Experiment.Rows (region L (W i)) B)
    (P : (↥L.leaf → Word B m) → ℝ) (K : ↥L.nodes → Word B m → Law B) : Prop where
  input : ∀ x, Tendsto (fun i => moment (L := region L (W i)) ν (R i) x) l (𝓝 (P x))
  rows : ∀ z x y, Tendsto (fun i => (channel H (R i) z x).mass y) l
    (𝓝 ((K z x).mass y))

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem Converges.restored {H : Word B m → Law B} (h : Converges ν H l L W R P₀ K) :
    Converges ν H l L W (fun i => restore (R i) ∅ H) P₀ (fun _ => H) := by
  refine ⟨h.input,?_⟩
  rintro ⟨⟨_|i,z⟩,hz⟩ x y
  · exact tendsto_const_nhds
  simp [channel,restore]
  exact tendsto_const_nhds

theorem Converges.draw (h : Converges ν ρ.kernel l L W R P₀ K)
    (t : Balance.Track B ρ J b G) (f : (L.Index → B) → ℝ) :
    Tendsto (fun i => Window.draw ν t (R i) (f ∘ extract (L := region L (W i)) b)) l (𝓝 (value (L := L) P₀ K f)) := by
  let v := fun i => value (L := L) (moment (L := region L (W i)) ν (R i)) (channel (L := region L (W i)) ρ.kernel (R i)) f
  have he : Tendsto v l (𝓝 (value (L := L) P₀ K f)) := by
    unfold v value term
    refine tendsto_finsetSum _ fun y _ => ((h.input (root y)).mul ?_).mul_const (f y)
    exact tendsto_finsetProd _ fun z _ => h.rows z (data y z) (y (.inr z))
  refine he.congr' (.of_forall fun i => Eq.trans ?_ (TreeLaw.draw ν t (R i) f).symm)
  dsimp only [v,value]
  refine sum_congr rfl fun y _ => congrArg (· * f y) (congrArg (moment (L := region L (W i)) ν (R i) (root (L := L) y) * ·) ?_)
  refine prod_congr rfl fun z _ => ?_
  rcases z with ⟨⟨_|i,z⟩,hz⟩ <;> rfl

def cost (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (y : L.Index → B) :=
  ∏ z : ↥Z, p.factor z (data y ⟨(k+1,z.val),hz z z.property⟩)

omit [Fintype B] [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem cost_eq (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (b : U → B) (x : L.State B U) :
    cost p hz (extract b x) = Window.price p b k x :=
  prod_congr rfl fun z _ => congrArg (p.factor z) (feed_succ x (hz z z.property))

theorem Converges.priced (h : Converges ν ρ.kernel l L W R P₀ K)
    (t : Balance.Track B ρ J b G) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (A : Finset L.Index) (f : (↥A → B) → ℝ) :
    Tendsto (fun i => Window.draw ν t (R i) (Cut.marked (L := region L (W i)) p b k A f)) l
      (𝓝 (value (L := L) P₀ K (fun y => cost p hz y * f (A.restrict y)))) := by
  refine (h.draw t (fun y => cost p hz y * f (A.restrict y))).congr'
    (.of_forall fun i => congrArg (Window.draw ν t (R i)) ?_)
  funext x
  exact congrArg (· * f (stopped (L := region L (W i)) A b x)) (cost_eq (L := region L (W i)) p hz b x)

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

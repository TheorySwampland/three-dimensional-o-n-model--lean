module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.BlockPrice

/-! A raw mark can depend on all spins and private variables of
its own box. The distant continuation sees exactly the usual wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Frontier
open scoped Classical ProbabilityTheory

open Shield.Layer
open Layer.Sensor (board)
open Joining.History (Stage Disclosure)
open Layer.Spot (probes reweight Priced Repeat Enclosed Local)
open Raw (Draw Probe Weight)
open NonGaussian
open Raw.Exchange (beyond)
open Recovery.Letter (Word)
open scoped ENNReal

variable {B U : Type} {m : ℕ} {L : Experiment.Layout m} {b : U → B}
    {σ : Layer.Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T} {q : T → Spot L s.length}
    [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    {d : Bias (board σ b)}
    {μ ν : Weight L.region (L.State B U)}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {w : T → Weight L.region (L.State B U)}
    {D : Frontier.Layout T}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]
    {J : Set T} {a : T → Draw L.region (L.State B U) → ℝ}
    {C : T → Finset (Finset T)} {θ : ℝ} {err : T → ℝ}

open Shield.Lattice (Mesh Space Archive Folder Choice Renewal course ratio theta gain)
open Real (exp)
variable {A : Type} [Fintype T] [Fintype A] [DecidableEq A]
    {r₀ k R m₀ pivot last N : ℕ} {c p α δ β A₀ : ℝ}
    {M : Mesh T R k} {u : ScaleMap M c r₀} {Y : Archive A}
    {F : Folder M Y p (ratio k (R^2) m₀)}

def Supports {n : ℕ} (q : T → Spot L n) (J : Set T)
    (a : T → Draw L.region (L.State B U) → ℝ) : Prop :=
  ∀ j ∈ J, ∀ x y, (Layer.total (L.letter B U) (q j).raw (q j).tree).same x y → a j x = a j y

set_option maxHeartbeats 850000 in
omit [Fintype T] in
theorem panel [IsProbabilityMeasure μ.law]
    (hξ : IsFreeBoundaryState betaChi ξ) (hk : (board σ b).Feeds K)
    (h : ∀ i, (q i).Fits σ) (e : Local σ b (q t) ξ K μ (w t))
    (ha : ∀ j, D.apart t j → (q j).Apart (q t))
    (hi : ∀ S ∈ C t, ∀ j ∈ S, neighborhood (q j).raw ⊆ (q t).raw ∧ (q j).tree ⊆ (q t).tree)
    (hJ : ∀ S ∈ C t, ∀ j ∈ S, j ∉ J) (hl : Supports q J a)
    (hb : ∀ j ∈ J, Bounded (a j)) (h₀ : 0 ≤ err t) (h₁ : err t ≤ 1) :
    let V := probes σ b s q w
    let X := plan V θ C J a err
    let ex := ((beyond (Λ := L.region) (q t).raw (q t).tree).join (V t).wall).outside L.region
    let P := (w t).posterior (V t).wall
    Boundary X D μ.law t ex P ∧ (t ∈ J → Restores X μ.law t ex P) := by
  have p := Spot.parcel q σ b w (h t)
  refine boundary (V := probes σ b s q w) (L := D) (F := a) (θ := θ) (δ := err) (C := C) (p.box hk) hξ e.left e.right (fun u v he => e.balance u v (p.cross he))
    (total_within ((q t).fixed σ b (w t) (h t)))
    (fun S hS j hj => total_within (((q j).wall σ b (w j) (h j)).trans
      (total_mono (hi S hS j hj).1 (hi S hS j hj).2))) hJ
    (fun j hj => ((q j).wall σ b (w j) (h j)).trans (Spot.away q σ b (ha _ hj)))
    (fun j hj => ((q j).fixed σ b (w j) (h j)).trans
      ((total_mono (subset_neighborhood _) (Subset.refl _)).trans (Spot.away q σ b (ha _ hj))))
    ?_ ?_ hb h₀ h₁
  · exact fun he x y => (hl t he y _ (total_within (total_mono (Subset.refl _) (Subset.refl _))
      x y)).symm
  intro j hj he x y hxy
  exact hl j hj _ _ (((total_mono (subset_neighborhood _) (Subset.refl _)).trans
    (Spot.away q σ b (ha _ he))).same hxy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end

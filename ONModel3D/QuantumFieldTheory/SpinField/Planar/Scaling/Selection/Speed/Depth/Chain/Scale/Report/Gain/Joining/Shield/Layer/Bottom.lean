module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Pixel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restart

/-! On the sensor generation the actual positive array is the
independent reading of the given true spins. Its restricted word
is therefore an admissible observation for the terminal estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics
open Carrier MeasureTheory NonGaussian
open UniqueCFT.Report (Law)
open Experiment (Rows PricesAt Independent)
open Frontier.Letter.Physical (indexDecidable)
open Carrier.Balance (Image attach)
open LayerBridge.Exterior (read)


variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {N k ℓ : ℕ} {P : Recovery.Letter.Sensor (Word B m) 0 ℓ}
    {a : Stage (Word B m × U)} {δ : ℝ}


open Stress.Fixed.Construction.Mesh.Root.Block (index tile)
open Frontier.Letter.Physical (pixel_array sensor_mean)
variable {Q : Recovery.Letter.Sensor B 0 ℓ} {r : Rows L B}
    {t₀ : ℕ} {i₀ : Site} {C : Finset Site} {q : Spot L s.length}
    {θ : ↥(box N) → Pixel L} {z₀ : Pixel L}

namespace Spot

structure Bottom {b : U → B} (q : Spot L s.length) (σ : Sensor L) (θ : ↥(box N) → Pixel L)
    (z₀ : Pixel L) (ℓ : ℕ) (i₀ : Site) (t₀ : ℕ) (C : Finset Site) : Prop where
  root : q.home = .inl z₀
  label : ∀ j ∈ q.mothers, ∃ i, j = .inl (θ i)
  wide : ∀ j : ↥(box N), j.val ∈ StatisticalMechanics.move i₀ (box t₀) → Sum.inl (θ j) ∈ q.mothers
  center : σ z₀ ⊆ tile 0 ℓ i₀
  cover : ∀ j, index 0 ℓ j ∈ StatisticalMechanics.move i₀ (box t₀) \ C →
    j ∈ L.region ∧ j ∈ (q.known σ b s).pins
  outer : ∀ j ∈ (q.known σ b s).pins ∪ q.rim, index 0 ℓ j ∉ C

attribute [local instance 2000] indexDecidable

variable (τ : Balance.Track B ρ J b G) {Z : Finset Site}
    (p : PricesAt B m Z) (k : ℕ) (hν : IsFreeBoundaryState betaChi ν)

def Bottom.ground (h : Bottom (b := b) q σ θ z₀ ℓ i₀ t₀ C) (hi : Function.Injective θ)
    (hr : ∀ η i, r.sensor (θ i).1 (θ i).2 (read L.region η) = Q.read η i.val) :
    Ground (r.restart τ p k hν).base ν Q N (q.known σ b s).pins q.rim (σ z₀) C i₀ t₀
      (stopped q.mothers b) where
  word x i := x (.inl (θ i))
  onto := by
    let η : Pattern 2 L.region := fun j => Stress.Fixed.exterior 0 j.val
    exact (Image.of_mean (sensor_mean τ r η hi)).surj
  local_eq x y he := by
    funext j
    obtain ⟨i,he'⟩ := h.label _ j.property
    change extract b x j.val = extract b y j.val
    rw [he']
    exact congrFun he i
  earlier _ _ he j hj := congrFun he ⟨_,h.wide j hj⟩
  center := h.center
  cover := h.cover
  outer := h.outer
  sample _ hf := pixel_array hν τ r hi (Q := fun σ i => Q.read σ i.val) hr hf

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end

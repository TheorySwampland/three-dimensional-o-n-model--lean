module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.After
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Low

/-! A physical chain before the choice of a comparison interval.
The history at an origin keeps its low column and the exact recorded
coefficient at every lag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference
open Selection.Meet.Reading (Hilbert)
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (power)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Sweep (History)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A}

structure Measurement (I : Type) [Fintype I] (ν : ProbabilityMeasure Ω) (U : Channel (width m) A)
    (β : Group3 →* Equiv.Perm A) (q : ℕ → Letters A) where
  law : Law A
  flat : ∀ g b, law.mass (β g b) = law.mass b
  κ : ℝ
  δ : ℝ
  C : ℝ
  η : ℝ
  positive : 0 < κ
  amplitude : 0 < C
  ℓ : ℕ → ℕ
  P : ∀ j, Recovery.Letter.Sensor A 0 (ℓ j)
  low : ℕ → (I → ℝ) → Ω → ℝ
  coef : ℕ → (Ω → ℝ) → I → ℝ
  add : ∀ i x y, low i (x+y) = fun σ => low i x σ+low i y σ
  smul : ∀ i (a : ℝ) x, low i (a • x) = fun σ => a*low i x σ
  even : ∀ i x, low i x ∈ Even ν
  support : ∀ i x, DependsOn (low i x) (box (width (ℓ i)) : Set Site)

def chain (q : ℕ → Letters A) (a i : ℕ) := q (a+(i+1))

variable (Y : Measurement I ν U β q)

def Active (a n : ℕ) : Prop :=
  ∃ s : ℕ, ∃ 𝒱 : ℕ → Set (Ω → A → ℝ),
    ∃ h : Stage ν m s n U Y.law β (fun i => Y.ℓ (a+i)) (fun i => Y.P (a+i))
      (fun i => q (a+i)) Y.κ Y.δ Y.C Y.η (fun i => Y.low (a+i)) (fun i => Y.coef (a+i)) 𝒱,
    ∀ i t : ℕ, i+t < n+1 → ∀ j ≥ 4, Tree.Visits ν (q (a+i)).toMeasure id
      (Recovery.Layer.Band.Tree.power (Meet.Terminal.rule h.interior) t) j Y.δ

structure Entry (I : Type) (q : ℕ → Letters A) (a : ℕ) where
  Λ : ∀ i, (I → ℝ) →ₗ[ℝ] Hilbert (q (a+i))
  history : History I (chain q a)

instance {a : ℕ} : Inhabited (Entry I q a) where
  default := ⟨fun _ => 0,⟨0,fun _ _ => 0,0,fun _ _ => 0,0⟩⟩

structure Recorded {a : ℕ} (n : ℕ) (E : Entry I q a) : Prop where
  reads : ∀ i < n, ∀ x, Reads (reader (Y.P (a+(i+1)))) ν (E.Λ (i+1) x)
    (spread (grid (width (Y.ℓ (a+i))) m) (Y.low (a+i) x)) fun _ _ => 0
  kernel : ∀ i < n, ∀ x : I, ∀ l, E.history.M i (i+l+1) (Pi.single x 1) =
    kernelAt m (fun j => width (Y.ℓ (a+j))) (fun j => Y.low (a+j)) (fun j => Y.coef (a+j))
      i (Pi.single x 1) l
  expansion : ∃ (hh : ∀ j, Homogeneous (chain q a j))
    (h : ∀ j S x, 0 < entries (chain q a j) S x)
    (hs : ∀ j < n, U.push (chain q a j) = chain q a (j+1))
    (Z : ∀ j, Hilbert (chain q a j)),
    Couple.Expansion hh h hs (fun i => E.Λ (i+1)) E.history.M E.history.L Z E.history.b E.history.W

def Moments : Prop :=
  ∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∃ d' > (0:ℝ), ∃ D' > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {a n : ℕ} {E : Entry I q a},
      Active Y a n → Recorded Y n E → ∀ h : ∀ j S x, 0 < entries (chain q a j) S x,
      (∀ i < n, ∀ x : I, Decays (chain q a i) (2*k) d D (canon (h i) (E.Λ (i+1) (Pi.single x 1)))) ∧
      ∀ i l, i+l+1 ≤ n → ∀ x : I, Decays (chain q a (i+l+1)) (2*k) d' (D'*ρ^l)
        (canon (h (i+l+1)) (E.history.L i (i+l+1) (Pi.single x 1)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

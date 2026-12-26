module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.MinorNorm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Apply

/-! The actual kept protocol and the static estimates on its dyadic labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P : Protocol ↥(slab s w R) K} {ι : Type} {𝒯 : Test i j ν R L J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}

/-- Parameters of a screened experiment at one radius. -/
structure Setup (𝒯 : Test i j ν R L J A P ι) (g : ℕ → Record K → SpinConfiguration N → ℝ)
    (m : ℕ) (v : ℝ) : Prop where
  two : 2 ≤ N.val
  ne : i ≠ j
  keep : Keeping P (signal i j _) 𝒯.pass g
  reg : Regular (signal i j (slab s w R)) ν.toMeasure
  radius : 0 < R
  thin : w ≤ 1
  high : 1 ≤ A
  first : 10 ≤ L
  floor : (2:ℝ)^(A+1) ≤ L
  last : J = lastOrder A R
  trunc : L ≤ J
  many : 2*J ≤ m
  positive : 0 < v
  small : v ≤ 1

namespace Setup

variable (E : Setup 𝒯 g m v)

def board (E : Setup 𝒯 g m v) : Board ν.toMeasure s w R K J where
  T := E.keep.walk E.reg
  Q := scaled i j ν R _
  tame := tame_scaled E.two E.ne R _
  site := P.site
  m := m
  Λ := Slice.slabScale s w R (zero_le_one.trans E.high) ((by decide : 1 ≤ 10).trans E.first) E.positive

theorem good {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 4 + 402/δ ≤ A)
    (b : ι) {k : ℕ} {ξ : Record K}
    (h : Current P k (center P (signal i j _) ν.toMeasure (g K) k ξ)
      (scaled i j ν R (slab s w R)) δ)
    (hk : k ≤ (𝒯.stop b).val) (E : Setup 𝒯 g m v) :
    LowSmall (center P (signal i j _) ν.toMeasure (g K) k ξ) (scaled i j ν R (slab s w R))
      (𝒯.mirror b) R (𝒯.order b) A :=
  h.low hδ hδ' hA E.radius (E.first.trans (𝒯.range b).1)
    (E.floor.trans (Nat.cast_le.mpr (𝒯.range b).1)) ((𝒯.range b).2.trans_eq E.last)
    fun a ha => 𝒯.behind b a ((Nat.le_of_lt ha).trans hk)

def Passed (E : Setup 𝒯 g m v) (b : ι) (k : Fin K) (ξ : Record K)
    (r : ℕ) (p : ℤ) (t : ℤ) (z : ℝ) : Prop :=
  ∀ (e : Fin r) (B : Finset (Fin r)),
    let M := center P (signal i j _) ν.toMeasure (g K) k ξ
    let X := Cap.table A L R p E.board.Q M (Cap.slots A R p e (band _ t z R)) B
    √(norm (7/2) (gram (fun F => P.cond (signal i j _) ν.toMeasure k
      (fun η σ => 𝒯.pass b η σ * F σ) ξ) X)) ≤ Cap.Trial.baseSize r * Cap.factor e (z^(1/50:ℝ)) B

theorem passed {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 4 + 402/δ ≤ A)
    (b : ι) {k : Fin K} {ξ : Record K}
    (hπ : 1/2 ≤ P.cond (signal i j _) ν.toMeasure k (g K) ξ)
    (h : Current P k (center P (signal i j _) ν.toMeasure (g K) k ξ)
      (scaled i j ν R (slab s w R)) δ) (hf : fixed 𝒯 k ξ)
    (hl : (𝒯.start b).val ≤ k.val) (hu : k.val ≤ (𝒯.stop b).val)
    (t : ℤ) {z : ℝ} (hz : 1/R ≤ z) (hz' : z ≤ 1) :
    E.Passed b k ξ (𝒯.order b) (𝒯.mirror b) t z :=
  fun e B => fixed_norm E.two E.ne E.radius
    (fun x => ⟨(mem_slab.mp x.property).2.1,((mem_slab.mp x.property).1 0).2⟩)
    E.keep b hπ (E.good hδ hδ' hA b h hu) (hf b hl hu) e t z hz hz' B

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end

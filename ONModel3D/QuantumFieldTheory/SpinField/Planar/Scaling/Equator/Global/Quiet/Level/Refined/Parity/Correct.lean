module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Charge
import Mathlib.Tactic.Ring

/-! A finite primitive corrected with a single chart exterior. It
represents all regular separated cuts whose ends are missed by the
same small windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {ι : Type*} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {U A B S : Finset ι} {f : Finset ι → ℝ}

open Refined.Valuation Finset

variable {p : Grid ι}

def cost (M : Finset ι → VonNeumannAlgebra H) (x Ω : H) (S : Finset ι) :=
  Corner.Mix.reading (M S) x Ω

def changeAt (M : Finset ι → VonNeumannAlgebra H) (x Ω : H) (U A B : Finset ι) :=
  (observed M x U A B).toReal - (observed M Ω U A B).toReal

def single (M : Finset ι → VonNeumannAlgebra H) (x Ω : H) (p : Grid ι)
    (f : Finset ι → ℝ) :=
  corrected (p.energy f) (cost M x Ω) (outerInfo M x - outerInfo M Ω)

def Represents (M : Finset ι → VonNeumannAlgebra H) (x Ω : H) (f : Finset ι → ℝ)
    (U A B : Finset ι) : Prop :=
  four f U A B = changeAt M x Ω U A B + four (cost M x Ω) U A B

omit [Fintype ι] in
theorem Represents.project (h : Represents M x Ω f U A B)
    (hs : ∀ i ∈ A, ∀ j ∈ B, p.separated i j) :
    four (p.energy f - cost M x Ω) U A B = changeAt M x Ω U A B := by
  rw [four_sub,p.four_energy f hs,h,add_sub_cancel_right]

structure Readable (M : Finset ι → VonNeumannAlgebra H) (x : H) (U A B : Finset ι) : Prop where
  exterior : FiniteInfo x (outside M) (M (U ∪ A ∪ B))
  charge : observed M x U A B ≠ ⊤

variable [TopologicalSpace.SeparableSpace H]

theorem Bounded.single_cross (m : Bounded M Ω) (hx : ‖x‖ = 1)
    (hu : Disjoint U A) (hv : Disjoint U B) (ha : Disjoint A B)
    (h : Exact M U) (h₁ : Exact M (U ∪ A)) (h₂ : Exact M (U ∪ B))
    (h₃ : Exact M (U ∪ A ∪ B)) (hf : Readable M x U A B) (hg : Readable M Ω U A B)
    (hs : ∀ i ∈ A, ∀ j ∈ B, p.separated i j)
    (hc : Represents M x Ω f U A B) (hd : Represents M x Ω f (rest U A B) A B) :
    Represents M x Ω (single M x Ω p f) U A B := by
  have hX := m.outer_cross hx hu hv ha h h₁ h₂ h₃ hf.exterior hf.charge
  have hY := m.outer_cross m.vacuum.unit hu hv ha h h₁ h₂ h₃ hg.exterior hg.charge
  have he : four (outerInfo M x - outerInfo M Ω) U A B =
      four (p.energy f - cost M x Ω) U A B -
        four (p.energy f - cost M x Ω) (rest U A B) A B := by
    rw [four_sub,hX,hY,hc.project hs,hd.project hs,changeAt,changeAt]
    ring
  rw [Represents,single,four_corrected hu hv ha he,p.four_energy f hs]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity

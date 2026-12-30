module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Spaced
import Mathlib.Tactic.Linarith

/-! From the symmetric single-region value on a finite partition
to the observed conditional charge of two crossed windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {T : Finset ι}

open Refined.Cell Refined.Parity
open Refined.Valuation (Grid observed four)

variable {x Ω : H} {p : Grid (Finset ι)} {wide : Finset ι → Finset ι → Prop}
    {f : Finset (Finset ι) → ℝ}

def onRegion (M : Set ℂ → VonNeumannAlgebra H) (A : Set ℂ) (D : ι → Set ℂ) (x Ω : H)
    (p : Grid (Finset ι)) (f : Finset (Finset ι) → ℝ) (E : Set ℂ) :=
  Parity.single (algebra M A D) x Ω p f (index A D E)

theorem join_indices (d : Resolves A D E) (e : Resolves A D F) :
    index A D (E ∩ F) ∪ index A D (F \ closure E) = index A D F ∧
    index A D (E ∩ F) ∪ index A D (E \ closure F) = index A D E ∧
    index A D (E ∩ F) ∪ index A D (F \ closure E) ∪ index A D (E \ closure F) =
      index A D (E ∪ F) := by
  rw [index_inter e,index_sdiff d,index_sdiff e,index_union]
  refine ⟨?_,?_,?_⟩ <;> ext i <;>
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] <;> tauto

theorem observed_eq (c : Cell.Chart M A D) (d : Resolves A D E) (e : Resolves A D F)
    (h : Crossed E F) (x : H) :
    observed (algebra M A D) x (index A D (E ∩ F)) (index A D (F \ closure E))
      (index A D (E \ closure F)) = info x M E F := by
  rw [observed,(join_indices d e).2.1,d.algebra_eq c,(d.inter e).algebra_eq c,
    (e.sdiff d).algebra_eq c,info_left c.net h]

def Inside (M : Set ℂ → VonNeumannAlgebra H) (A : Set ℂ) (x Ω : H) (E : Set ℂ) : Prop :=
  FiniteInfo x (M A).commutant (M E) ∧ FiniteInfo Ω (M A).commutant (M E)

theorem Inside.indexed (g : Inside M A x Ω E) (c : Cell.Chart M A D) (d : Resolves A D E) :
    Within (algebra M A D) x Ω (index A D E) := by
  rw [Within,Parity.outside,c.full,d.algebra_eq c]
  exact g

theorem Inside.mono (g : Inside M A x Ω E) (w : Seamless M) (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1)
    (h : F ⊆ E) : Inside M A x Ω F :=
  ⟨g.1.mono hx le_rfl (w.planar.isotone h),g.2.mono hΩ le_rfl (w.planar.isotone h)⟩

structure ClosedPair (M : Set ℂ → VonNeumannAlgebra H) (A E F : Set ℂ) : Prop where
  left : InteriorExact M A E
  right : InteriorExact M A F
  common : InteriorExact M A (E ∩ F)
  whole : InteriorExact M A (E ∪ F)

theorem cross [TopologicalSpace.SeparableSpace H] (c : Cell.Chart M A D)
    (t : Tested (algebra M A D) x Ω wide f) (d : Resolves A D E) (e : Resolves A D F)
    (h : Crossed E F) (hc : ClosedPair M A E F) (g : Inside M A x Ω (E ∪ F))
    (hd : Far wide p (index A D (F \ closure E)) (index A D (E \ closure F))) :
    let u := onRegion M A D x Ω p f
    Form.corner M E F x Ω = u E + u F - u (E ∩ F) - u (E ∪ F) := by
  obtain ⟨h₁,h₂,h₃⟩ := join_indices d e
  have hu : Disjoint (E ∩ F) (F \ closure E) :=
    disjoint_left.mpr fun _ hz hz' => hz'.2 (subset_closure hz.1)
  have hv : Disjoint (E ∩ F) (E \ closure F) :=
    disjoint_left.mpr fun _ hz hz' => hz'.2 (subset_closure hz.2)
  have ha : Disjoint (F \ closure E) (E \ closure F) :=
    disjoint_left.mpr fun _ hz hz' => hz.2 (subset_closure hz'.1)
  have he := t.cross (index_disjoint (e.sdiff d) hu) (index_disjoint (d.sdiff e) hv)
    (index_disjoint (d.sdiff e) ha) ((d.inter e).exact c hc.common)
    (by rw [h₁]; exact e.exact c hc.right) (by rw [h₂]; exact d.exact c hc.left)
    (by rw [h₃]; exact (d.union e).exact c hc.whole)
    (by rw [h₃]; exact g.indexed c (d.union e)) hd
  rw [Parity.Represents,changeAt,observed_eq c d e h,observed_eq c d e h,
    four,four,h₃,h₁,h₂] at he
  simp only [Parity.cost,d.algebra_eq c,e.algebra_eq c,(d.inter e).algebra_eq c,
    (d.union e).algebra_eq c] at he
  dsimp only [onRegion]
  rw [Form.corner,Read.Mix.direction_unit t.unit,t.unit,one_pow,one_mul]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

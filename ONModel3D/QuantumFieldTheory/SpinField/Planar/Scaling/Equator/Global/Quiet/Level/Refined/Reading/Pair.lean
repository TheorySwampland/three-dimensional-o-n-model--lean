module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Caps

/-! The core-to-exterior and separated pair corrections in the
latitude table use the same function on resolved regions. -/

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

variable [TopologicalSpace.SeparableSpace H]

theorem pair (c : Cell.Chart M A D) (t : Tested (algebra M A D) x Ω wide f)
    (d : Resolves A D E) (e : Resolves A D F) (h : Disjoint E F)
    (he : InteriorExact M A E) (hf : InteriorExact M A F)
    (hu : InteriorExact M A (E ∪ F)) (g : Inside M A x Ω (E ∪ F))
    (hx : FiniteInfo x (M E) (M F)) (hΩ : FiniteInfo Ω (M E) (M F))
    (hd : Far wide p (index A D E) (index A D F)) :
    let u := onRegion M A D x Ω p f
    Form.joint (M E) (M F) x Ω - mutualInfo Ω (M E) (M F) = u E + u F - u (E ∪ F) := by
  have ht := t.pair (index_disjoint e h) (d.exact c he) (e.exact c hf)
    (by rw [← index_union]; exact (d.union e).exact c hu)
    (by rw [d.algebra_eq c,e.algebra_eq c]; exact hx)
    (by rw [d.algebra_eq c,e.algebra_eq c]; exact hΩ)
    (by rw [← index_union]; exact g.indexed c (d.union e)) hd
  dsimp only at ht
  rw [← index_union,d.algebra_eq c,e.algebra_eq c] at ht
  exact ht.symm

omit [TopologicalSpace.SeparableSpace H] in
theorem shell_indices (d : Resolves A D E) (h : E ⊆ F) :
    Disjoint (index A D (F \ closure E)) (index A D E) ∧
      index A D (F \ closure E) ∪ index A D E = index A D F := by
  rw [index_sdiff d]
  refine ⟨Finset.disjoint_left.mpr (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 h₂),?_⟩
  ext i
  have hi : i ∈ index A D E → i ∈ index A D F := fun hi => index_mono h hi
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem ring (c : Cell.Chart M A D) (t : Tested (algebra M A D) x Ω wide f)
    (d : Resolves A D E) (e : Resolves A D F) (h : E ⊆ F)
    (hi : InteriorExact M A E) (hl : InteriorExact M A F)
    (hm : InteriorExact M A (F \ closure E)) (hg : ExteriorExact M A F)
    (hn : ExteriorExact M A (F \ closure E)) (ht : InteriorExact M F E)
    (g : Inside M A x Ω F)
    (hx : FiniteInfo x (M E) (M F).commutant) (hΩ : FiniteInfo Ω (M E) (M F).commutant)
    (hd : Far wide p (index A D E) (index A D F)ᶜ) :
    let u := onRegion M A D x Ω p f
    Form.exterior (M E) (M F) x Ω - mutualInfo Ω (M E) (M F).commutant =
      u E + u F - u (F \ closure E) := by
  obtain ⟨hu,hw⟩ := shell_indices d h
  have hs := e.sdiff d
  have hv := t.ring hu (hs.exact c hm) (d.exact c hi)
    (by rw [hw]; exact e.exact c hl) (hs.exact_compl c hn) (by rw [hw]; exact e.exact_compl c hg)
    (by rw [hw,d.algebra_eq c,e.algebra_eq c,hs.algebra_eq c]; exact ht)
    (by rw [hw,d.algebra_eq c,e.algebra_eq c]; exact hx)
    (by rw [hw,d.algebra_eq c,e.algebra_eq c]; exact hΩ)
    (by rw [hw]; exact g.indexed c e) (p := p) (by rw [hw]; exact hd)
  dsimp only at hv
  rw [hw,d.algebra_eq c,e.algebra_eq c] at hv
  exact hv.symm

open Physical (core hull)

theorem cap_ring {κ : ℝ} (hκ : κ ∈ Ioo (1:ℝ) 2)
    (c : Cell.Chart M (envelope κ) D) (t : Tested (algebra M (envelope κ) D) x Ω wide f)
    (d : Resolves (envelope κ) D (core κ)) (e : Resolves (envelope κ) D (hull κ))
    (hc : Caps M κ) (g : Inside M (envelope κ) x Ω (hull κ))
    (hx : FiniteInfo x (M (core κ)) (M (hull κ)).commutant)
    (hΩ : FiniteInfo Ω (M (core κ)) (M (hull κ)).commutant)
    (hd : Far wide p (index (envelope κ) D (core κ)) (index (envelope κ) D (hull κ))ᶜ) :
    let u := onRegion M (envelope κ) D x Ω p f
    Form.exterior (M (core κ)) (M (hull κ)) x Ω - Physical.ring Ω M κ =
      u (core κ) + u (hull κ) - u (Cell.shell κ) :=
  ring c t d e (subset_closure.trans (Physical.core_inside hκ)) hc.core_in hc.hull_in
    hc.shell_in hc.hull_out hc.shell_out hc.annulus g hx hΩ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

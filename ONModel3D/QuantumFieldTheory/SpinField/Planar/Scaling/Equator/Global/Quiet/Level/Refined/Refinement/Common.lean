module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Spacing

/-! A common refinement joins the two finite lists of windows. A
single primitive on that refinement compares both chart energies,
so no information estimate for an interior window is lost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement


open Set
open Refined.Cell (tile tile_mem border code code_mem pack pack_tiles algebra index Resolves)
open Refined.Parity (Tested)

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {A E : Set ℂ} {D : ι → Set ℂ} {F : κ → Set ℂ} {j : ι → κ} {z : ℂ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}

open Refined.Valuation (Grid edge)
open Refined.Parity (single)
open Refined.Cell (Fine)

variable {x Ω : H} {p : Grid (Finset ι)}
    {f : Finset (Finset ι) → ℝ} {g : Finset (Finset κ) → ℝ}
    {r s : ℝ}

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem joined (c : Cell.Chart M A D) (d : Cell.Chart M A F) :
    Cell.Chart M A (Sum.elim D F) := by
  refine ⟨c.net,c.open_base,c.bounded,?_,?_,?_⟩
  · rintro (i|j)
    · exact c.opened i
    exact d.opened j
  · rintro (i|j)
    · exact c.inside i
    exact d.inside j
  rintro (i|j)
  · exact c.seams i
  exact d.seams j

theorem Extends.finer (h : Extends M A D F j) (hf : Fine (tile A D) r) : Fine (tile A F) r :=
  fun i _ hz _ hw => hf _ _ (h.subset i hz) _ (h.subset i hw)

theorem Extends.transport (h : Extends M A D F j)
    (t : Tested (algebra M A D) x Ω (Cell.apart (tile A D) r) f)
    (u : Tested (algebra M A F) x Ω (Cell.apart (tile A F) s) g)
    (hg : Ignores (live A F) g) (hs : s ≤ r)
    (hp : ∀ i k, p.separated i k → Cell.apart (tile A D) r i k) (d : Resolves A D E) :
    single (algebra M A D) x Ω p f (index A D E) =
      single (algebra M A F) x Ω (lift p (forget j)) g (index A F E) := by
  rw [h.agrees.single t u hp (h.apart hs),Function.comp_apply]
  exact ((live_algebra M A F).single hg _ _ _).eq (h.index_eq d)

universe v

variable {γ : Type v} [DecidableEq γ] [Fintype γ] {G : γ → Set ℂ} {k : γ → κ}
    {q : Grid (Finset γ)} {b : ℝ} {u : Finset (Finset γ) → ℝ}

theorem compare (h₁ : Extends M A D F j) (h₂ : Extends M A G F k)
    (t : Tested (algebra M A D) x Ω (Cell.apart (tile A D) r) f)
    (v : Tested (algebra M A G) x Ω (Cell.apart (tile A G) b) u)
    (w : Tested (algebra M A F) x Ω (Cell.apart (tile A F) s) g)
    (hg : Ignores (live A F) g) (hr : s ≤ r) (hb : s ≤ b)
    (hp : ∀ i k, p.separated i k → Cell.apart (tile A D) r i k)
    (hq : ∀ i k, q.separated i k → Cell.apart (tile A G) b i k)
    (d : Resolves A D E) (e : Resolves A G E) :
    let P := lift p (forget j)
    let Q := lift q (forget k)
    2 * (single (algebra M A D) x Ω p f (index A D E) -
      single (algebra M A G) x Ω q u (index A G E)) =
      edge (Q.project (P.energy g)) (index A F E) -
      edge (P.project (Q.energy g)) (index A F E) := by
  rw [h₁.transport t w hg hr hp d,h₂.transport v w hg hb hq e]
  exact Grid.adjacent _ _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Reinsert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Reduction
import Mathlib.Tactic.Linarith

/-! Identify the packed graph measurement with the inserted lattice test at each legal scale before taking the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Cylinder (extent)
open Initial.Place (Invariant)
open Power (shift)
open Placement (empty)
open MvPowerSeries

variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {γ : ℝ} (r : Room F q η γ)
    (U : Values n (A → Mass F q))
    (law : Letter.Pattern A → Jet ℂ n) (hy : AnalyticAt ℝ y 0)
    (hr : Initial.Place.Invariant F (Full.printed ψ η o y))
    (h₀ : 0 < q)
    (he : ∀ t : Letter.Pattern A, Local.read (multiply n
      ((Cylinder.layout F t.1 h₀ r.upper).product η r.fit.one r.upper)
      (fun i => Local.letter U (t.2 (t.1.equivFin.symm i))))
        (Local.openTest hn ψ r.fit.one r.upper η o y) = law t)

def markedSlot (U : Values n (A → Mass F q)) (g : Fin 2 → A → ℝ) (c : Fin 2) :=
  ∑ a, g c a • Local.letter U a

local notation "Λ" => exteriorRead hn ψ r.fit.one r.upper η o y

include he hr hy in
theorem graph_test (h : Plan F q x j l) (m : ℕ) {E : Finset Site}
    (hf : (scale F (j+m)).val * (extent E + q) ≤ q)
    (H : (↥E → A) → Jet ℂ n) {s : Fin k → Site} (hs : Function.Injective s)
    (hd : Disjoint E (extentOf s))
    (hx : ∀ i, x i = (scale F (j+m)).val • embed (s i))
    (g : Fin 2 → A → ℝ) (c : Fin k → Fin 2) :
    pair (Λ empty) (multiply n ((h.layout m univ).product η r.fit.one r.upper)
      (Fin.cons (pack η r.fit.one r.upper U E (j+m) hf H) (markedSlot U g ∘ c))) =
      test (fun z : ↥(extentOf s) → A => ∏ i, g (c i) (z (ticket s i)))
        (insertAt law H 0) := by
  refine tail_reading hs _ _ (Local.letter U) (g ∘ c) (Λ empty) _ (fun z => ?_)
  rw [Full.read_empty r.fit.one r.upper η o hn ψ hy]
  refine compares hn ψ η o y r.fit.one h₀ r.upper U law hy hr he E
    (extentOf s) H (j+m) hf k (numbering hs) (h.layout m univ) hd rfl ?_ ?_ z
  · intro i
    exact congrArg ((scale F l).val • ·) (hx i)
  intro i
  simp only [Plan.layout,Plan.lengths,Fin.cons_zero,Fin.cons_succ,Plan.depth,mem_univ,ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Grid

/-! Assemble one common lattice comparison for the blank cell, the active child gap and all exterior strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Flow.Slot (scale Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local.Point (pointMap pointMap_apply)
open Recovery.Local.Grid (selected point)
open Mark.Book (Remote)

variable {η : Wide} {γ : ℝ} {j : ℕ} {r : Room F q η γ}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    {V I : Values n (Mass F q)}
    {A : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q)}
    {h₀ : 0 ≤ q} {h : Window F q u k S a}

open Filter
open Cylinder (extent)

variable {B : Type} [Fintype B] (U : Values n (B → Mass F q)) (D : Finset Site)
    (H : (↥D → B) → Jet ℂ n) {p t : ℕ}



variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (o : F.Tables) {x : (ι → ℝ) → Table.Map F.Tone}

theorem samples (hx : AnalyticAt ℝ x 0)
    (hr : Initial.Place.Invariant F (Full.printed ψ η o x))
    (hu : u < 1/2) (ha : a.val = (b^t)⁻¹) (hp : ∃ p : ℤ, a.val = F.period^p)
    (hb : 1 < b) (hh : F.ratio.val^p = b)
    {l : List ℝ} {C β : ℝ}
    (hs : SpectrumBound r (exteriorRead hn ψ r.fit.one r.upper η o x) A l C β)
    {d : ℕ} (hf : (scale F (p*d)).val * (extent D + q) ≤ q)
    (hd : (scale F (p*d)).val * (1+q) ≤ q)
    (he : Expansion r h₀ (exteriorRead hn ψ r.fit.one r.upper η o x) A (p*d) V
      (pack η r.fit.one r.upper U D (p*d) hf H)) :
    Samples U D H r p t a b (exteriorRead hn ψ r.fit.one hu η o x) V := by
  intro k S h hS hc W
  have hg := (pow_pos F.ratio.property 3).trans hs.larger
  have hβ := beyond p hh hb hs.larger
  have hl := sample_window hn ψ o hx hr hu W hS hc hp p (d+t) hb hh
    (scale_grid p d t hh ha) hd hg hβ hs.bound he
  refine hl.eventual ?_
  filter_upwards [eventually_ge_atTop (d+t)] with j hj
  have eq : slab U D H r p t h W b j = ∑ i ∈ selected ((b^j)⁻¹) S,
      gridValue r (pack η r.fit.one r.upper U D (p*d) hf H) h W b p (d+t) j i :=
    Finset.sum_congr rfl fun i _ => sampleAt_value U D H r p d t hf h W j hj i
  rw [eq,sub_self]
  exact Submodule.zero_mem _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

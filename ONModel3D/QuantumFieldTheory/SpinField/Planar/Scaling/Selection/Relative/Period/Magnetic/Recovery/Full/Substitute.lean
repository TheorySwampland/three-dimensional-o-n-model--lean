module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Operator

/-! A magnetic leg may be replaced inside a larger layout while all other jets are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Window (shrink)
open Initial.Place (Invariant)
open Placement (Layout)
open Local (multiply)
open Report (Replacement)
open MvPowerSeries
open scoped Classical

variable {κ ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Network.Flow.Frame κ} {q u γ Δ σ : ℝ} {n M k d : ℕ} {η : Wide}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    {L T : Layout F q u k} {i : Fin k}
    {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (B : Replacement F q Δ σ) (y : (ι → ℝ) → Table.Map F.Tone)

local notation "W" => Mass F q
local notation "E" => (Fin 2 → W)

def compress (B : Replacement F q Δ σ) (c : Fin 2) (d : ℕ) (v : Table.Map F.Tone) :
    E →L[ℝ] W :=
  (B.main d c v).comp (B.first v) + (B.residual d v).comp (ContinuousLinearMap.proj c)

theorem compress_apply (c : Fin 2) (d : ℕ) (v : Table.Map F.Tone) (X : E) :
    compress B c d v X =
      ((B.factor v)⁻¹)^d • (B.first v X • B.leg c v) + B.residual d v (X c) := rfl

theorem compress_analytic (c : Fin 2) (d : ℕ) :
    AnalyticAt ℝ (compress B c d) B.base :=
  (Slot.analytic_comp (B.analytic_main d c) B.analytic_first).add
    (Slot.analytic_comp (B.analytic_residual d) analyticAt_const)

def Substitute (r : Room F q η γ) (P : Probes n F q) : Prop :=
  ∀ (O : Family), Mark.Book.Remote F O → ∀ X : Values n E,
    (∀ j, Mark.Orbit.project (X j) = X j) → ∀ c d,
    pair (P O) (fun j => shrink r d (X j c)) =
      pair (P O) (apply (expand hn ψ (compress B c d ∘ y)) X)

variable {hn ψ B y} {r : Room F q η γ}

theorem Substitute.insert (hs : Substitute hn ψ B y r P)
    (h : Chart η P R) (g : Chart η Q R) (hr : Invariant F R)
    (e : Aligned L T i d) (hc : Open L i) (X : Values n E)
    (hx : ∀ j, Mark.Orbit.project (X j) = X j) (c : Fin 2)
    {U V : Fin k → Values n W} (he : ∀ j, j ≠ i → U j = V j)
    (hu : U i = fun j => X j c) (hv : V i = apply (expand hn ψ (compress B c d ∘ y)) X) :
    multiply n (T.product η r.fit.one r.upper) U -
      multiply n (L.product η r.fit.one r.upper) V ∈ kernel Q := by
  refine e.insert r g h hr hc he fun O ho => ?_
  rw [hu,hv]
  exact hs O ho X hx c d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end

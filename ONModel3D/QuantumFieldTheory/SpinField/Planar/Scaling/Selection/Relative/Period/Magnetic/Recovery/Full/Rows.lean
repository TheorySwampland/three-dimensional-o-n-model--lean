module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Compare

/-! Sum the physical replacement across all active sets and Fourier coefficients of the same channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

section
open Network Network.Flow Finset Filter MvPowerSeries
open Slot (Mass)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open scoped Classical

variable {ι X A : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Z : ι → MvPowerSeries ι ℝ} {n M : ℕ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {N : Submodule ℝ (Values n X)} {u v : A → (ι → ℝ) → X}

theorem sum_kernel (hu : ∀ i, AnalyticAt ℝ (u i) 0) (hv : ∀ i, AnalyticAt ℝ (v i) 0)
    (he : ∀ i, expand hn ψ (u i) - expand hn ψ (v i) ∈ N) :
    expand hn ψ (fun z => ∑ i, u i z) - expand hn ψ (fun z => ∑ i, v i z) ∈ N := by
  rw [expand_sum hn ψ hu,expand_sum hn ψ hv,← sum_sub_distrib]
  exact N.sum_mem fun i _ => he i

theorem weighted_kernel (f : A → ℝ) (hu : ∀ i, AnalyticAt ℝ (u i) 0)
    (hv : ∀ i, AnalyticAt ℝ (v i) 0)
    (he : ∀ i, expand hn ψ (u i) - expand hn ψ (v i) ∈ N) :
    expand hn ψ (fun z => ∑ i, f i • u i z) - expand hn ψ (fun z => ∑ i, f i • v i z) ∈ N := by
  rw [expand_weighted hn ψ f hu,expand_weighted hn ψ f hv,← sum_sub_distrib]
  exact N.sum_mem fun i _ => by rw [← smul_sub]; exact N.smul_mem _ (he i)
end

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Local (letter multiply)
open Initial.Step (stage level mask)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Report.Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
    (s : Active m S.r) (j : Fin s.val.card → Mode A)
local notation "I" => Fin s.val.card
local notation "E" => (A → Mass F u)


open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    {M : ℕ} (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {y : (ι → ℝ) → Table.Map F.Tone} {U : (ι → ℝ) → A → Mass F u}
    (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = S.op.base) (hu : AnalyticAt ℝ U 0)

include hu


variable {K : Reference.Channel (width m) A}

omit [DecidableEq ι] in
theorem direct_analytic (η : Wide) (K : Reference.Channel (width m) A) :
    AnalyticAt ℝ (direct S H η K ∘ U) 0 := by
  refine AnalyticAt.pi (f := fun c z => direct S H η K (U z) c) fun c => ?_
  unfold direct
  refine Finset.analyticAt_fun_sum _ fun a _ => (analyticAt_const (v := probability K c a)).smul ?_
  exact (grid S H).analytic_product η S.protect S.region.small
    (p := fun i z => U z (a i)) (fun i => letter_analytic hu _)

include hy hy₀

omit [DecidableEq ι] in
theorem printed_analytic (η : Wide) :
    AnalyticAt ℝ (fun z => printedRow S H η (y z) (U z)) 0 := by
  refine AnalyticAt.pi (f := fun c z => printedRow S H η (y z) (U z) c) fun c => ?_
  unfold printedRow
  exact Finset.analyticAt_fun_sum _ fun θ _ => Finset.analyticAt_fun_sum _ fun s _ =>
    Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_const (v := S.weights.coefficient c θ s.val j)).smul
        (top_analytic S H s j hy hy₀ hu η)


set_option maxHeartbeats 1500000 in
theorem compare_sum {r : Room F u η γ} (h : Chart η P R) (g : Chart η Q R)
    (hr : Invariant F R) (hb : 1 < b) (hs : Substitute hn ψ S.op y r P)
    (hv : ∀ i, Mark.Orbit.project (colors S (expand hn ψ U) i) = colors S (expand hn ψ U) i)
    (ht : ∀ᶠ z in 𝓝 0, ∑ a, U z a = Report.vacuum F u η)
    (hk : S.weights.Realizes K S.mark S.r) :
    expand hn ψ (direct S H η K ∘ U) -
      expand hn ψ (fun z => printedRow S H η (y z) (U z)) ∈ letterKernel Q := by
  refine mem_letterKernel.mpr fun c => ?_
  change letter (expand hn ψ (direct S H η K ∘ U)) c -
    letter (expand hn ψ (fun z => printedRow S H η (y z) (U z))) c ∈ _
  rw [← expand_letter hn ψ (direct_analytic S H hu η K),
    ← expand_letter hn ψ (printed_analytic S H hy hy₀ hu η)]
  simp only [Function.comp_apply,direct_expansion S H hk,printedRow]
  refine sum_kernel hn ψ (fun θ => ?_) (fun θ => ?_) (fun θ => ?_)
  · exact Finset.analyticAt_fun_sum _ fun s _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_const (v := S.weights.coefficient c θ s.val j)).smul (grid_analytic S H s j hu η)
  · exact Finset.analyticAt_fun_sum _ fun s _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_const (v := S.weights.coefficient c θ s.val j)).smul
        (top_analytic S H s j hy hy₀ hu η)
  refine sum_kernel hn ψ (fun s => ?_) (fun s => ?_) (fun s => ?_)
  · exact Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_const (v := S.weights.coefficient c θ s.val j)).smul (grid_analytic S H s j hu η)
  · exact Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_const (v := S.weights.coefficient c θ s.val j)).smul
        (top_analytic S H s j hy hy₀ hu η)
  exact weighted_kernel hn ψ (S.weights.coefficient c θ s.val)
    (fun j => grid_analytic S H s j hu η) (fun j => top_analytic S H s j hy hy₀ hu η)
    (fun j => compare S H s j hn ψ hy hy₀ hu h g hr hb hs hv ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Replace

/-! Changing all input letters by exterior-null jets preserves the update and its full derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step)
open Placement (Layout)
open Local (letter multiply)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Finset MvPowerSeries Filter
open scoped Classical Topology

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u γ Δ σ : ℝ} {n M m : ℕ} {η : Wide}
    {P : Probes n F u} {R : Family → Jet ℂ n}
    (S : Step F u Δ σ m A Θ) (K : Reference.Channel (width m) A)

local notation "W" => Mass F u
local notation "E" => (A → W)
local notation "I" => Child m S.r

def output (U : Values n E) (c : A) : Values n W :=
  ∑ a : I → A, probability K c a •
    multiply n (productMap S) (fun i => letter U (a i))

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {U V : (ι → ℝ) → A → Mass F u} (hu : AnalyticAt ℝ U 0) (hv : AnalyticAt ℝ V 0)

include hu

theorem output_eq (c : A) :
    letter (expand hn ψ (update S K ∘ U)) c = output S K (expand hn ψ U) c := by
  have he := expand_letter hn ψ ((analytic S K _).comp hu) c
  rw [← he]
  let x (a : I → A) (i : I) (z : ι → ℝ) := U z (a i)
  have hx (a : I → A) (i : I) : AnalyticAt ℝ (x a i) 0 :=
    ((ContinuousLinearMap.proj (a i) : E →L[ℝ] W).analyticAt _).comp hu
  have hf (a : I → A) : AnalyticAt ℝ (fun z => productMap S (fun i => x a i z)) 0 :=
    (productMap S).analyticAt.comp (AnalyticAt.pi (hx a))
  change expand hn ψ (fun z => ∑ a : I → A, probability K c a • productMap S (fun i => x a i z)) = _
  rw [expand_weighted hn ψ (probability K c) hf,output]
  refine sum_congr rfl fun a _ => congrArg (_ • ·) ?_
  rw [← Local.multiply_expand hn ψ _ _ (hx a)]
  exact congrArg (multiply n (productMap S)) (funext fun i => expand_letter hn ψ hu (a i))

variable (g : Chart S.η P R) (hr : Invariant F R)

include g hr hv

theorem update_congr (he : expand hn ψ U - expand hn ψ V ∈ letterKernel P) :
    expand hn ψ (update S K ∘ U) - expand hn ψ (update S K ∘ V) ∈ letterKernel P := by
  refine mem_letterKernel.mpr fun c => ?_
  change letter (expand hn ψ (update S K ∘ U)) c -
    letter (expand hn ψ (update S K ∘ V)) c ∈ _
  rw [output_eq S K hn ψ hu,output_eq S K hn ψ hv,output,output,← sum_sub_distrib]
  refine (kernel P).sum_mem fun a _ => ?_
  rw [← smul_sub]
  exact (kernel P).smul_mem _ (Local.Level.word g g hr (layout S) S.protect S.region.small he a)

theorem derivative_congr (he : expand hn ψ U - expand hn ψ V ∈ letterKernel P)
    {D H : Values n E} (hd : D - H ∈ letterKernel P) :
    derivative S K hn ψ U D - derivative S K hn ψ V H ∈ letterKernel P := by
  refine mem_letterKernel.mpr fun c => ?_
  change letter (derivative S K hn ψ U D) c - letter (derivative S K hn ψ V H) c ∈ _
  rw [derivative_letter S K hn ψ hu,derivative_letter S K hn ψ hv,← sum_sub_distrib]
  refine (kernel P).sum_mem fun a _ => ?_
  rw [← smul_sub,← sum_sub_distrib]
  exact (kernel P).smul_mem _ ((kernel P).sum_mem fun i _ =>
    Local.Level.slot g g hr (layout S) S.protect S.region.small he hd a i)

omit hv in
theorem derivative_mem {D : Values n E} (hd : D ∈ letterKernel P) :
    derivative S K hn ψ U D ∈ letterKernel P := by
  have he := derivative_congr S K hn ψ hu hu g hr
    (by rw [sub_self]; exact Submodule.zero_mem _) (D := D) (H := 0) (by rwa [sub_zero])
  rwa [map_zero,sub_zero] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end

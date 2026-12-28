module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Domain
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Uniqueness of a shrinking-width limit

A countable set of tests in the separated reflection region determines
the entire analytic reading. For preconnectedness, subtract the first
point of an ordinary configuration of distinct points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff
open TopologicalSpace Shell


variable {m : ℕ} {F G H : Config 2 (m+1) → ℝ}

theorem open_domain (m : ℕ) : IsOpen (domain m) :=
  (isOpen_injective_config _).preimage
    (continuous_iff_continuousAt.mpr fun y => (withCenter_analytic y).continuousAt)

theorem preconnected (m : ℕ) : IsPreconnected (domain m) := by
  let p (z : Config 2 (m+2)) : Config 2 (m+1) := fun i => z i.succ - z 0
  have hc : Continuous p :=
    continuous_pi fun i => (continuous_apply i.succ).sub (continuous_apply 0)
  have he : p '' {z | Function.Injective z} = domain m := by
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine Fin.cons_injective_iff.mpr ⟨?_, fun i j hij =>
        Fin.succ_injective _ (hz (sub_left_inj.mp hij))⟩
      rintro ⟨i,hi⟩
      exact sub_ne_zero.mpr (hz.ne (Fin.succ_ne_zero i)) hi
    · intro hv
      refine ⟨withCenter v, hv, ?_⟩
      funext i
      simp [p, withCenter]
  rw [← he]
  exact (UniqueCFT.isPreconnected_distinct_config (m+2)).image p hc.continuousOn

local instance (m : ℕ) : Nonempty (Outside.domain m) :=
  (Outside.nonempty m).to_subtype

def probe (m : ℕ) (i : ℕ) : Config 2 (m+1) :=
  (denseSeq (Outside.domain m) i).val

theorem probe_mem (m i : ℕ) : probe m i ∈ Outside.domain m :=
  (denseSeq (Outside.domain m) i).property

/-- An analytic candidate agreeing with the reference at the reflection probes. -/
structure Candidate (F H : Config 2 (m+1) → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ H (domain m)
  probes : ∀ i, H (probe m i) = F (probe m i)

theorem Candidate.unique (hg : Candidate F G) (hh : Candidate F H) :
    Set.EqOn G H (domain m) := by
  have hc {U : Config 2 (m+1) → ℝ} (hu : Candidate F U) :
      Continuous (fun z : Outside.domain m => U z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hu.analytic z (Outside.subset m z.property)).continuousAt.comp
        continuous_subtypeVal.continuousAt
  have he := (denseRange_denseSeq (Outside.domain m)).equalizer (hc hg) (hc hh)
    (funext fun i => (hg.probes i).trans (hh.probes i).symm)
  obtain ⟨v,hv⟩ := Outside.nonempty m
  have hf : G =ᶠ[𝓝 v] H := ((Outside.isOpen_domain m).eventually_mem hv).mono
    fun u hu => congrFun he ⟨u,hu⟩
  exact hg.analytic.eqOn_of_preconnected_of_eventuallyEq hh.analytic
    (preconnected m) (Outside.subset m hv) hf

theorem Candidate.jet_unique (hg : Candidate F G) (hh : Candidate F H)
    {v : Config 2 (m+1)} (hv : v ∈ domain m) (I : List (Fin m × Fin 3)) :
    jet G I v = jet H I v := by
  rw [jet_eq (hg.analytic v hv), jet_eq (hh.analytic v hv)]
  have he : ∀ J : List (Fin (m+1) × Fin 3),
      derivatives J G =ᶠ[𝓝 v] derivatives J H := by
    intro J
    induction J with
    | nil => exact ((open_domain m).eventually_mem hv).mono fun _ hu => hg.unique hh hu
    | cons q J ih =>
      exact ih.eventuallyEq_nhds.mono fun _ hu => congrArg
        (fun L : Config 2 (m+1) →L[ℝ] ℝ => L (Pi.single q.1 (Pi.single q.2 1))) hu.fderiv_eq
  exact (he _).eq_of_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end

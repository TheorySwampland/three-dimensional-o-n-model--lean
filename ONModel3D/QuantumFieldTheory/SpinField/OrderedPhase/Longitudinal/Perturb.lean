module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordWeight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Vary one coefficient of the affine record response. Subtracting the
two span containments only uses the chosen direction, so the lower
degrees do not require an observation identity for general cubics. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter Set
open scoped Topology

theorem exists_record_neighborhood :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ base ∈ U ∧ ∀ a ∈ U, IsRecordResponse (cubic a) := by
  obtain ⟨U,ho,hb,hU⟩ := exists_cubic_profile
  refine ⟨U,ho,hb,fun a ha => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hU a ha
  exact ⟨fun u _ => (hasDerivAt_cubic a u).continuousAt.continuousWithinAt,h₁,h₂,h₃⟩

theorem isRecordResponse_base : IsRecordResponse (cubic base) := by
  obtain ⟨_,_,hb,hU⟩ := exists_record_neighborhood
  exact hU _ hb

theorem cubic_perturb_apply (k : Fin 4) (t u : ℝ) :
    cubic (base + t • Pi.single k 1) u = 1/2 + u/4 + t * u^k.val := by
  rw [← cubic_base]
  fin_cases k <;> norm_num [cubic,Pi.single_apply] <;> ring

theorem eventually_record_perturb (k : Fin 4) :
    ∀ᶠ t : ℝ in 𝓝 0, IsRecordResponse (cubic (base + t • Pi.single k 1)) := by
  obtain ⟨U,ho,hb,hU⟩ := exists_record_neighborhood
  have hc : Continuous (fun t : ℝ => base + t • Pi.single k 1) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => base + t • Pi.single k 1) (𝓝 0) (𝓝 base) := by
    simpa only [zero_smul,add_zero] using hc.tendsto 0
  exact (ht.eventually (ho.mem_nhds hb)).mono fun _ ha => hU _ ha

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (S T : (Fin 4 → ℝ) →ₗ[ℝ] V)

theorem mem_of_span_perturb (k : Fin 4) (W : Submodule ℝ V)
    (hbase : S base ∈ W) (hk : S (Pi.single k 1) ∈ W)
    (h0 : T base ∈ Submodule.span ℝ {S base})
    (ht : ∀ᶠ t : ℝ in 𝓝[>] 0, IsRecordResponse (cubic (base + t • Pi.single k 1)) →
      T (base + t • Pi.single k 1) ∈ Submodule.span ℝ {S (base + t • Pi.single k 1)}) :
    T (Pi.single k 1) ∈ W := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hr := (eventually_record_perturb k).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t,ht₀,hrec,hspan⟩ := (hp.and (hr.and ht)).exists
  have hS : S (base + t • Pi.single k 1) ∈ W := by
    rw [map_add,map_smul]
    exact W.add_mem hbase (W.smul_mem t hk)
  have hT := (Submodule.span_singleton_le_iff_mem _ W).mpr hS (hspan hrec)
  have hdiff := W.sub_mem hT ((Submodule.span_singleton_le_iff_mem _ W).mpr hbase h0)
  rw [map_add,map_smul,add_sub_cancel_left] at hdiff
  exact (W.smul_mem_iff ht₀.ne').mp hdiff

theorem mem_of_record_span
    (h : ∀ a, IsRecordResponse (cubic a) → T a ∈ Submodule.span ℝ {S a})
    (k : Fin 4) (W : Submodule ℝ V) (hbase : S base ∈ W) (hk : S (Pi.single k 1) ∈ W) :
    T (Pi.single k 1) ∈ W :=
  mem_of_span_perturb S T k W hbase hk (h _ isRecordResponse_base)
    (Eventually.of_forall fun _ => h _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

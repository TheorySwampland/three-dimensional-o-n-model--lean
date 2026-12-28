module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A cylinder needs convergence in measure only on its finitely many
magnetic windows. Extracting a common almost surely convergent
subsequence and using the deterministic bound gives mean-square
convergence for the whole sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {U : Set (Point 2)} {Y : Field 2 → ℝ}
    {F : ℕ → Ξ → Field 2} {G : Ξ → Field 2}

private theorem extract (ht : ∀ f : Magnetic.Window U, TendstoInMeasure ρ
    (fun n ξ => F n ξ f.val) atTop (fun ξ => G ξ f.val)) (s : Finset (Magnetic.Window U)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ᵐ ξ ∂ρ, ∀ f ∈ s,
      Tendsto (fun n => F (v n) ξ f.val) atTop (𝓝 (G ξ f.val)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,ae_of_all _ fun _ _ hf => (Finset.notMem_empty _ hf).elim⟩
  | @insert f s _ ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    obtain ⟨v,hv,hv'⟩ := ((ht f).comp hu.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨u ∘ v,hu.comp hv,?_⟩
    filter_upwards [hu',hv'] with ξ hξ hξ' g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact hξ'
    exact (hξ g hg).comp hv.tendsto_atTop

variable [IsFiniteMeasure ρ]

theorem Cylinder.converges_on (h : Cylinder U Y) (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (ht : ∀ f : Magnetic.Window U, TendstoInMeasure ρ (fun n ξ => F n ξ f.val)
      atTop (fun ξ => G ξ f.val)) :
    Tendsto (fun n => ∫ ξ, (Y (F n ξ) - Y (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := h.bounded
  have hm := h.continuous.measurable
  obtain ⟨s,P,hP⟩ := h
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨v,_,hv⟩ := extract (F := fun n => F (u n)) (fun f => (ht f).comp hu) s
  let E (n : ℕ) (ξ : Ξ) := (Y (F (u (v n)) ξ) - Y (G ξ))^2
  have hE (n) : Measurable (E n) := ((hm.comp (hF _)).sub (hm.comp hG)).pow_const 2
  have hbound (n : ℕ) (ξ : Ξ) : ‖E n ξ‖ ≤ (C+C)^2 := by
    unfold E
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (hb _) (hb _))) _
  have hzero : ∀ᵐ ξ ∂ρ, Tendsto (fun n => E n ξ) atTop (𝓝 0) := by
    filter_upwards [hv] with ξ hξ
    have he : Tendsto (fun n => Y (F (u (v n)) ξ)) atTop (𝓝 (Y (G ξ))) := by
      rw [hP]
      refine (P.continuous.tendsto _).comp (tendsto_pi_nhds.mpr ?_)
      exact fun i => hξ i.val i.property
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using
      ((he.sub (tendsto_const_nhds (x := Y (G ξ)))).pow 2)
  have hh := tendsto_integral_of_dominated_convergence (F := E) (f := fun _ => 0)
    (fun _ => (C+C)^2) (fun n => (hE n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hbound n)) hzero
  rw [integral_zero] at hh
  exact ⟨v,hh⟩

theorem Cylinder.converges (h : Cylinder U Y) (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ (fun n ξ => F n ξ f)
      atTop (fun ξ => G ξ f)) :
    Tendsto (fun n => ∫ ξ, (Y (F n ξ) - Y (G ξ))^2 ∂ρ) atTop (𝓝 0) :=
  h.converges_on hF hG (fun f => ht f.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior

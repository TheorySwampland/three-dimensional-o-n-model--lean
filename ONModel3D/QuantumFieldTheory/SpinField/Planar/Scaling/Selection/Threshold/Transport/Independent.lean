module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Frame
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Instances.Matrix

/-! A lower bound on one Gram determinant suffices in place of
convergence of every Gram entry to an orthonormal table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Filter Metric Set
open scoped Topology InnerProductSpace

variable {X : Type*} [TopologicalSpace X] {F : X → Fiber} {p : X}
    {P : Fiber} {k : ℕ}

def IndependentSizeAt (F : X → Fiber) (p : X) (k : ℕ) : Prop :=
  ∃ (K : Set (F p).E) (δ : ℝ), IsCompact K ∧ 0 < δ ∧
    ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 p,
      ∀ x : Fin k → (F q).E, (∀ i, x i ∈ (F q).cubic) → Orthonormal ℝ x →
        ∃ y : Fin k → (F p).E, (∀ i, y i ∈ K) ∧
          δ ≤ (Matrix.gram ℝ y).det ∧
          (∀ i, ‖(F p).heat (y i) - Real.exp (-3) • y i‖ ≤ ε) ∧
          ∀ i, infDist (y i) (F p).invariant ≤ ε

def IndependentAt (F : X → Fiber) (p : X) : Prop :=
  IndependentSizeAt F p ((F p).multiplicity + 1)

theorem IndependentSizeAt.limit (h : IndependentSizeAt F p k)
    (hf : ∃ᶠ q in 𝓝 p, k ≤ (F q).multiplicity) :
    ∃ y : Fin k → (F p).E, LinearIndependent ℝ y ∧
      ∀ i, y i ∈ (F p).invariant ∧ y i ∈ level (F p).heat 3 := by
  obtain ⟨K,δ,hK,hδ,ht⟩ := h
  let ε := fun n : ℕ => 1 / (n + 1 : ℝ)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (n : ℕ) :
      ∃ y : Fin k → (F p).E, (∀ i, y i ∈ K) ∧ δ ≤ (Matrix.gram ℝ y).det ∧
        (∀ i, ‖(F p).heat (y i) - Real.exp (-3) • y i‖ ≤ ε n) ∧
        ∀ i, infDist (y i) (F p).invariant ≤ ε n := by
    obtain ⟨q,hq,hε⟩ := (hf.and_eventually (ht (ε n) (by unfold ε; positivity))).exists
    obtain ⟨x,hx,ho⟩ := (F q).exists_frame hq
    exact hε x hx ho
  choose v hv hdet hheat hinv using hchoose
  have hc : IsCompact {z : Fin k → (F p).E | ∀ i, z i ∈ K} :=
    isCompact_pi_infinite fun _ => hK
  obtain ⟨w,_,σ,hσ,hw⟩ := hc.isSeqCompact (x := v) hv
  have hlim := tendsto_pi_nhds.mp hw
  have he' := he.comp hσ.tendsto_atTop
  refine ⟨w,?_,fun i => ⟨?_,?_⟩⟩
  · apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
    have hd : Continuous (fun y : Fin k → (F p).E => (Matrix.gram ℝ y).det) :=
      (continuous_matrix fun i j => (continuous_apply i).inner (𝕜 := ℝ) (continuous_apply j)).matrix_det
    exact (hδ.trans_le (ge_of_tendsto' ((hd.tendsto _).comp hw) (fun n => hdet (σ n)))).ne'
  · apply ((F p).invariant_closed.mem_iff_infDist_zero ⟨0,(F p).invariant.zero_mem⟩).mpr
    exact le_antisymm (le_of_tendsto_of_tendsto'
      (((continuous_infDist_pt ((F p).invariant : Set (F p).E)).tendsto _).comp (hlim i)) he'
      (fun n => hinv (σ n) i)) infDist_nonneg
  · apply Module.End.mem_eigenspace_iff.mpr
    change (F p).heat (w i) = Real.exp (-3) • w i
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto'
      (((((F p).heat.continuous.tendsto _).comp (hlim i)).sub
        ((hlim i).const_smul (Real.exp (-3)))).norm) he' (fun n => hheat (σ n) i))

theorem IndependentSizeAt.bound (h : IndependentSizeAt F p k)
    (hh : ∀ d ∈ (F p).bottoms, 3 < d) (hf : ∃ᶠ q in 𝓝 p, k ≤ (F q).multiplicity) :
    k ≤ (F p).multiplicity := by
  obtain ⟨v,hi,hv⟩ := h.limit hf
  have hc (i) := (F p).cubic_of_high hh (hv i).1 (hv i).2
  have h' : LinearIndependent ℝ (fun i => (⟨v i,hc i⟩ : (F p).cubic)) :=
    LinearIndependent.of_comp (F p).cubic.subtype hi
  simpa only [Fintype.card_fin,Fiber.multiplicity] using h'.fintype_card_le_finrank

theorem IndependentAt.multiplicity_le (h : IndependentAt F p)
    (hh : ∀ d ∈ (F p).bottoms, 3 < d) :
    ∀ᶠ q in 𝓝 p, (F q).multiplicity ≤ (F p).multiplicity := by
  by_contra! hf
  exact (Nat.not_succ_le_self _) (IndependentSizeAt.bound h hh hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
end

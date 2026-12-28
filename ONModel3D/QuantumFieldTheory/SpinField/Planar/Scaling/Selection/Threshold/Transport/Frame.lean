module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Multiplicity
import Mathlib.Topology.Order.Compact

/-! Transport of an individual finite magnetic table at energy three.
Only its Gram entries, heat residuals and invariant errors are compared.
The choices need not define a map on the physical band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Filter Metric Set
open scoped Topology InnerProductSpace

variable {X : Type*} [TopologicalSpace X] {F : X → Fiber} {p : X}
    {P : Fiber} {k : ℕ}

/-- Errors for a proposed table in the reference space. -/
structure Errors (P : Fiber) {k : ℕ} (y : Fin k → P.E) (ε : ℝ) : Prop where
  gram : ∀ i j, |⟪y i, y j⟫_ℝ - (if i = j then 1 else 0)| ≤ ε
  heat : ∀ i, ‖P.heat (y i) - Real.exp (-3) • y i‖ ≤ ε
  invariant : ∀ i, infDist (y i) P.invariant ≤ ε

/-- A compact set of possible entries is chosen at the reference law.
The comparison is required for a single prescribed table size. -/
def FrameSizeAt (F : X → Fiber) (p : X) (k : ℕ) : Prop :=
  ∃ K : Set (F p).E, IsCompact K ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 p,
    ∀ x : Fin k → (F q).E, (∀ i, x i ∈ (F q).cubic) → Orthonormal ℝ x →
      ∃ y : Fin k → (F p).E, (∀ i, y i ∈ K) ∧ Errors (F p) y ε

/-- One more vector than the reference multiplicity is enough. -/
def FrameAt (F : X → Fiber) (p : X) : Prop :=
  FrameSizeAt F p ((F p).multiplicity + 1)

theorem Errors.limit {ε : ℕ → ℝ} {v : ℕ → Fin k → P.E} {y : Fin k → P.E}
    (he : Tendsto ε atTop (𝓝 0)) (hv : ∀ n, Errors P (v n) (ε n))
    (ht : Tendsto v atTop (𝓝 y)) :
    Orthonormal ℝ y ∧ ∀ i, y i ∈ P.invariant ∧ y i ∈ level P.heat 3 := by
  have hy := tendsto_pi_nhds.mp ht
  constructor
  · refine orthonormal_iff_ite.mpr fun i j => ?_
    have h := le_of_tendsto_of_tendsto'
      ((((hy i).inner (𝕜 := ℝ) (hy j)).sub_const (if i = j then 1 else 0)).abs)
      he (fun n => (hv n).gram i j)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  intro i
  constructor
  · apply (P.invariant_closed.mem_iff_infDist_zero ⟨0,P.invariant.zero_mem⟩).mpr
    exact le_antisymm (le_of_tendsto_of_tendsto'
      (((continuous_infDist_pt (P.invariant : Set P.E)).tendsto _).comp (hy i)) he
      (fun n => (hv n).invariant i)) infDist_nonneg
  · apply Module.End.mem_eigenspace_iff.mpr
    change P.heat (y i) = Real.exp (-3) • y i
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto'
      ((((P.heat.continuous.tendsto _).comp (hy i)).sub
        ((hy i).const_smul (Real.exp (-3)))).norm) he (fun n => (hv n).heat i))

theorem FrameSizeAt.limit (h : FrameSizeAt F p k)
    (hf : ∃ᶠ q in 𝓝 p, k ≤ (F q).multiplicity) :
    ∃ y : Fin k → (F p).E, Orthonormal ℝ y ∧
      ∀ i, y i ∈ (F p).invariant ∧ y i ∈ level (F p).heat 3 := by
  obtain ⟨K,hK,ht⟩ := h
  let ε := fun n : ℕ => 1 / (n + 1 : ℝ)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (n : ℕ) :
      ∃ y : Fin k → (F p).E, (∀ i, y i ∈ K) ∧ Errors (F p) y (ε n) := by
    obtain ⟨q,hq,hε⟩ := (hf.and_eventually (ht (ε n) (by unfold ε; positivity))).exists
    obtain ⟨x,hx,ho⟩ := (F q).exists_frame hq
    exact hε x hx ho
  choose v hv herr using hchoose
  have hc : IsCompact {z : Fin k → (F p).E | ∀ i, z i ∈ K} :=
    isCompact_pi_infinite fun _ => hK
  obtain ⟨w,_,σ,hσ,hw⟩ := hc.isSeqCompact (x := v) hv
  exact ⟨w,Errors.limit (he.comp hσ.tendsto_atTop) (fun n => herr (σ n)) hw⟩

theorem FrameSizeAt.bound (h : FrameSizeAt F p k)
    (hh : ∀ d ∈ (F p).bottoms, 3 < d) (hf : ∃ᶠ q in 𝓝 p, k ≤ (F q).multiplicity) :
    k ≤ (F p).multiplicity := by
  obtain ⟨y,ho,hv⟩ := h.limit hf
  exact (F p).le_multiplicity (fun i => (F p).cubic_of_high hh (hv i).1 (hv i).2) ho

theorem FrameAt.multiplicity_le (h : FrameAt F p) (hh : ∀ d ∈ (F p).bottoms, 3 < d) :
    ∀ᶠ q in 𝓝 p, (F q).multiplicity ≤ (F p).multiplicity := by
  by_contra! hf
  exact (Nat.not_succ_le_self _) (FrameSizeAt.bound h hh hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.System

/-!
# Uniform control on a compact interval of moving mirrors

At a limiting height t the mirror is bounded by the fixed plane form
at distance t, whose height is t/2. The strict factor of two absorbs
the choice of rounded lattice layers.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

open Grading

namespace System

variable (P : System ν z n E) {x y : E}

variable {B v : ℝ}

theorem compact_mirror (hn : Tendsto n atTop atTop) (hv : 0 < v)
    (hB : ∀ t ∈ Set.Icc v u, Real.sqrt (P.plane t x x) < B * t ^ (-p)) :
    ∀ᶠ j in atTop, ∀ k : ℕ, (mesh (n j)).val * k ∈ Set.Icc v u →
      mirror ν ((P.source x).X j) k ≤ B * ((mesh (n j)).val * k) ^ (-p) := by
  by_contra! hf
  choose f k hf hk hb using fun i : ℕ => show ∃ j k : ℕ, i < j ∧
      (mesh (n j)).val * k ∈ Set.Icc v u ∧
      B * ((mesh (n j)).val * k) ^ (-p) < mirror ν ((P.source x).X j) k from by
    obtain ⟨j, ⟨k, hk, hb⟩, hj⟩ := (hf.and_eventually (eventually_gt_atTop i)).exists
    exact ⟨j, k, hj, hk, hb⟩
  have hg : Tendsto f atTop atTop := tendsto_atTop_mono (fun i => (hf i).le) tendsto_id
  obtain ⟨t, ht, φ, hφ, hh⟩ := isCompact_Icc.tendsto_subseq hk
  have ht' := hv.trans_le ht.1
  have hφ' := hg.comp hφ.tendsto_atTop
  have hl := ((P.plane_tendsto ht' x x).sqrt.comp hφ').eventually_lt
    ((hh.rpow_const (Or.inl ht'.ne')).const_mul B) (hB t ht)
  have hr := ((PointSource.fraction_limit hn (half_pos ht')).comp hφ').eventually_lt hh
    (half_lt_self ht')
  obtain ⟨i, hi, hi', hs⟩ :=
    (hl.and (hr.and (hφ'.eventually ((P.source x).support_fraction (half_pos ht'))))).exists
  have hle : ⌊t/2 * n (f (φ i))⌋₊ ≤ k (φ i) := by
    exact_mod_cast ((mul_lt_mul_iff_right₀ (mesh (n (f (φ i)))).property).mp hi').le
  exact (hb (φ i)).not_ge ((Real.sqrt_le_sqrt (form_anti P.free ((P.source x).bounded _)
    ((P.source x).support _) hs hle)).trans hi.le)

theorem compact_of_growth (hn : Tendsto n atTop atTop)
    (h : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), P.plane t x x ≤ C * t ^ (-2*p)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ v : ℝ, 0 < v →
      ∀ᶠ j in atTop, ∀ k : ℕ, (mesh (n j)).val * k ∈ Set.Icc v u →
        mirror ν ((P.source x).X j) k ≤ B * ((mesh (n j)).val * k) ^ (-p) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨δ, hδ, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC
  refine ⟨Real.sqrt |C| + 1, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu v hv
  refine P.compact_mirror hn hv fun t ht => ?_
  have ht' := hv.trans_le ht.1
  have hbound : P.plane t x x ≤ C * t ^ (-2*p) := hh ⟨ht', ht.2.trans_lt hu.2⟩
  have hsq : (Real.sqrt |C| * t ^ (-p)) ^ 2 = |C| * t ^ (-2*p) := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq, ← Real.rpow_add ht']
    ring_nf
  have he : P.plane t x x ≤ (Real.sqrt |C| * t ^ (-p)) ^ 2 :=
    hbound.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht'.le _)).trans_eq
      hsq.symm)
  refine (Real.sqrt_le_sqrt he).trans_lt ?_
  rw [Real.sqrt_sq (by positivity)]
  exact mul_lt_mul_of_pos_right (lt_add_one _) (Real.rpow_pos_of_pos ht' _)

end System

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end

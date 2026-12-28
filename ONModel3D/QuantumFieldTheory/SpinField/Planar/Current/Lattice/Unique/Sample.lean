module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Motion

/-!
# Local samples of a vector and their almost orthogonality

At every center and every radius there is a square-integrable function near
the center which reproduces the readings outside the ball. Two samples at a
large distance can be exchanged against samples of a radius comparable to
that distance. Their pairing therefore decays with the fourth power.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Stress.Multiple.Expansion (Mode)
open Stress.Multiple.Expansion.Window (width)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {p C : ℝ}
    {v : Fin 3 → Magnetic K Δ}


/-- An open ball in the Euclidean radius. -/
@[expose] def disk (x : Point 2) (r : ℝ) : Set (Point 2) :=
  {y | Critical.Interaction.radius (y - x) < r}

/-- Samples at radius r, contracted by the factor t. -/
structure Sampler (K : Kernel 2) (hm : HasProducts μ) (Δ : ℝ) (v : Fin 3 → Magnetic K Δ) (p C : ℝ)
    (A : Fin 3 → Spacing → Spacing → Point 2 → Space μ) : Prop where
  continuous : ∀ i r t, Continuous (A i r t)
  local' : ∀ i (r t : Spacing), t.val ≤ 1 → ∀ x, A i r t x ∈ regionSpace hm (disk x r.val)
  bound : ∀ i (r t : Spacing), t.val ≤ 1 → ∀ x, ‖A i r t x‖ ≤ C * (t.val ^ 2 * r.val ^ 2)⁻¹
  reads : ∀ i (r t : Spacing), t.val ≤ 1 → ∀ x, ∀ F ∈ outerSpace hm Δ x r,
    |⟪A i r t x,F⟫ - value K hm Δ (v i) r F x| ≤ C * (r.val ^ 2)⁻¹ * t.val ^ (p - 2) * ‖F‖

theorem exists_sampler (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hm : HasProducts μ)
    (hv : ∀ i, Mode (magneticExtension K) Δ 2 (v i)) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ A, Sampler K hm Δ v p C A := by
  choose N b c C hC hb hA using fun i => exists_local hν hS h ht hm (hv i) hp
  have hle (i) : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
  have hpos : 0 < ∑ j, C j := (hC 0).trans_le (hle 0)
  refine ⟨∑ j, C j, hpos, fun i r t x =>
    (t.val ^ 2 * r.val ^ 2)⁻¹ • packet hm Δ (b i) (c i) (width r t) x, ?_, ?_, ?_, ?_⟩
  · intro i r t
    unfold packet
    exact Continuous.const_smul (continuous_finsetSum _ fun k _ => Continuous.const_smul
      (place_continuous hm h.moments h.covariance (hb i k) _) (c i k))
        ((t.val ^ 2 * r.val ^ 2)⁻¹ : ℝ)
  · intro i r t ht' x
    have hx := (hA i x r t ht').1
    rw [regionSpace_ball hm (Window.regular hν hS h) h.moments] at hx
    refine Submodule.smul_mem _ _ (regionSpace_mono hm (fun y hy => ?_) hx)
    exact (show Critical.Interaction.radius (y - x) < r.val * t.val from hy).trans_le
      (mul_le_of_le_one_right r.property.le ht')
  · intro i r t ht' x
    have hr : 0 < r.val := r.property
    have ht₀ : 0 < t.val := t.property
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hA i x r t ht').2.1.trans (hle i)) (by positivity)
  · intro i r t ht' x F hF
    have hr : 0 < r.val := r.property
    have ht₀ : 0 < t.val := t.property
    have he := (hA i x r t ht').2.2 ⟨F, hF⟩
    rw [value_eq hm (v i) hF, reading, real_inner_smul_left, mul_inv, mul_comm (t.val ^ 2)⁻¹,
      mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have ht2 : (t.val ^ 2)⁻¹ = t.val ^ (-2 : ℝ) := by
      rw [Real.rpow_neg ht₀.le, Real.rpow_two]
    rw [ht2]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    have hq : 0 ≤ (r.val ^ 2)⁻¹ * (t.val ^ (p - 2) * ‖F‖) := by positivity
    change (r.val ^ 2)⁻¹ * (C i * t.val ^ (p - 2) * ‖F‖) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right (hle i) hq]

/-- The reading of a function of a region does not depend on the radius. -/
theorem value_radius (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ) {D : VectorKernel}
    (hD : Neutral K Δ D v) (i : Fin 3) {U : Set (Point 2)} (hU : IsOpen U) {F : Space μ}
    (hF : F ∈ regionSpace hm U) {x : Point 2} {r s : Spacing} (hr : x ∈ clear U r)
    (hs : x ∈ clear U s) : value K hm Δ (v i) r F x = value K hm Δ (v i) s F x := by
  have hspan : ∀ G ∈ Submodule.span ℝ {P | ∃ a : Block, Within U a ∧ Apart a ∧ P = raw hm a},
      G ∈ regionSpace hm U ∧ value K hm Δ (v i) r G x = value K hm Δ (v i) s G x := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨a, ha, hd, rfl⟩ := hG
      have hmem := raw_mem hm ha
      refine ⟨hmem, ?_⟩
      rw [value_eq hm (v i) (mem_outer hm Δ hmem hr), value_eq hm (v i) (mem_outer hm Δ hmem hs)]
      exact (reading_apart hν hS h hm hD i (ha.mono fun y hy => hr y hy) hd _ rfl).trans
        (reading_apart hν hS h hm hD i (ha.mono fun y hy => hs y hy) hd _ rfl).symm
    | zero =>
      have hz (q : Spacing) : value K hm Δ (v i) q (0 : Space μ) x = 0 := by
        have := value_smul (r := q) (x := x) hm (v i) (0 : ℝ)
          (Submodule.zero_mem (outerSpace hm Δ x q))
        rwa [zero_smul, zero_mul] at this
      exact ⟨Submodule.zero_mem _, (hz r).trans (hz s).symm⟩
    | add G H _ _ hG hH =>
      refine ⟨Submodule.add_mem _ hG.1 hH.1, ?_⟩
      rw [value_add hm (v i) (mem_outer hm Δ hG.1 hr) (mem_outer hm Δ hH.1 hr),
        value_add hm (v i) (mem_outer hm Δ hG.1 hs) (mem_outer hm Δ hH.1 hs), hG.2, hH.2]
    | smul c G _ hG =>
      refine ⟨Submodule.smul_mem _ c hG.1, ?_⟩
      rw [value_smul hm (v i) c (mem_outer hm Δ hG.1 hr),
        value_smul hm (v i) c (mem_outer hm Δ hG.1 hs), hG.2]
  have hF' := hF
  rw [regionSpace_eq_apart hm h.moments hU] at hF'
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hF'
  have ht (q : Spacing) (hq : x ∈ clear U q) :
      Tendsto (fun k => value K hm Δ (v i) q (g k) x) atTop (𝓝 (value K hm Δ (v i) q F x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hn := (hlim.sub (tendsto_const_nhds (x := F))).norm.const_mul ((q.val ^ 2)⁻¹ * ‖v i‖)
    rw [sub_self, norm_zero, mul_zero] at hn
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hn
    rw [Real.norm_eq_abs, ← value_sub hm (v i) (mem_outer hm Δ (hspan _ (hg k)).1 hq)
      (mem_outer hm Δ hF hq), mul_assoc]
    exact value_bound hν hS h hm (v i) q _ x
  exact tendsto_nhds_unique (ht r hr) ((ht s hs).congr fun k => (hspan _ (hg k)).2.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end

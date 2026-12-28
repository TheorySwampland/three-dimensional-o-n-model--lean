module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Dense

/-!
# The normal component vanishes in front of the plane

Every exponential of a source on the right side has a symmetric
approximation. Its normal component is then zero on the plane. Exponentials
span the functions of the half space, so the normal component against every
word in front of the plane is zero.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Positive (Magnetic outside)
open Stress.Multiple.Expansion (Mode)
open scoped Topology RealInnerProductSpace
open Stress.Shear.Net.Window (raw mass)
open Stress.Multiple.Expansion.Window (Block)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ δ : ℝ} {n : ℕ}
    {D : VectorKernel} {v : Fin 3 → Magnetic K Δ}

/-- Every exponential of a compact source on the right side has a symmetric
approximation on sparse cubes, for all small widths of the layer. -/
@[expose] def Approximates (hm : Scaling.FirstZero.RegularLaw μ) (hw : Reconstructs μ M W) : Prop :=
  ∀ f : SpinTest 2, HasCompactSupport ⇑f → tsupport ⇑f ⊆ {y | 0 < y 0} →
    ∀ F : Space μ, ⇑F =ᵐ[μ.toMeasure] (fun ω => Real.exp (ω f)) →
      ∃ N t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ →
        ∃ (m : ℕ) (c : Fin m → Point 2) (r : ℝ) (e : Equiv.Perm (Fin m)) (G : Space μ),
          Approximant hm hw F t N r c e G

theorem exponential_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hap : Approximates (Window.regular hν hS h) h.reconstruction) (hD : Neutral K Δ D v)
    (hδ : 0 < δ) {a : Block} (ha : Within {y | δ < y 0} a) (s : Fin a.n → ℝ) {r : Spacing}
    (hr : r.val ≤ δ) :
    value K (Window.regular hν hS h).products Δ (v 0) r
      (exponential (Window.regular hν hS h) ha s) 0 = 0 := by
  obtain ⟨hf, hs⟩ := blend_support ha s
  obtain ⟨N, t₀, ht₀, happ⟩ := hap (blend a s) hf
    (hs.trans fun y (hy : δ < y 0) => hδ.trans hy) _ (exponential_ae (Window.regular hν hS h) ha s)
  have hN : 0 ≤ N := by
    obtain ⟨m, c, r, e, G, hG⟩ := happ (t₀ / 2) (half_pos ht₀) (half_lt_self ht₀)
    exact (norm_nonneg _).trans hG.norm
  exact plane_zero hν hS h ht hD hδ (exponential_mem _ ha s) hN ht₀ happ rfl hr

theorem block_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hap : Approximates (Window.regular hν hS h) h.reconstruction) (hD : Neutral K Δ D v)
    (hδ : 0 < δ) {a : Block} (ha : Within {y | δ < y 0} a) {r : Spacing} (hr : r.val ≤ δ) :
    value K (Window.regular hν hS h).products Δ (v 0) r
      (raw (Window.regular hν hS h).products a) 0 = 0 := by
  let hm := Window.regular hν hS h
  let L : Space μ → ℝ := fun F => value K hm.products Δ (v 0) r F 0
  have h₀ : (0 : Point 2) ∈ clear {y | δ < y 0} r := half_clear (by simpa using hr)
  have hmem {F : Space μ} (hF : F ∈ regionSpace hm.products {y | δ < y 0}) :=
    mem_outer hm.products Δ hF h₀
  have hspan : ∀ G ∈ Submodule.span ℝ (Set.range (exponential hm ha)),
      G ∈ regionSpace hm.products {y | δ < y 0} ∧ L G = 0 := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨s, rfl⟩ := hG
      exact ⟨exponential_mem hm ha s, exponential_zero hν hS h ht hap hD hδ ha s hr⟩
    | zero =>
      refine ⟨Submodule.zero_mem _, ?_⟩
      have hh := value_smul hm.products (v 0) 0 (hmem (Submodule.zero_mem _))
      rwa [zero_smul, zero_mul] at hh
    | add F G _ _ hF hG =>
      refine ⟨Submodule.add_mem _ hF.1 hG.1, ?_⟩
      have hh := value_add hm.products (v 0) (hmem hF.1) (hmem hG.1)
      exact hh.trans (by rw [show value K hm.products Δ (v 0) r F 0 = 0 from hF.2,
        show value K hm.products Δ (v 0) r G 0 = 0 from hG.2, add_zero])
    | smul c F _ hF =>
      refine ⟨Submodule.smul_mem _ c hF.1, ?_⟩
      have hh := value_smul hm.products (v 0) c (hmem hF.1)
      exact hh.trans (by rw [show value K hm.products Δ (v 0) r F 0 = 0 from hF.2, mul_zero])
  let B := (r.val ^ 2)⁻¹ * ‖v 0‖
  have hB : 0 ≤ B := by positivity
  have hcl : raw hm.products a ∈ closure (Submodule.span ℝ (Set.range (exponential hm ha)) :
    Set (Space μ)) := raw_exponential hm ha
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  obtain ⟨G, hG, hd⟩ := Metric.mem_closure_iff.mp hcl (ε / (B + 1)) (by positivity)
  obtain ⟨hG₁, hG₂⟩ := hspan G hG
  have hh := value_sub hm.products (v 0) (hmem (raw_mem hm.products ha)) (hmem hG₁)
  rw [show value K hm.products Δ (v 0) r G 0 = 0 from hG₂, sub_zero] at hh
  rw [← hh, zero_add]
  refine (value_bound hν hS h hm.products (v 0) r _ 0).trans ?_
  rw [← mul_assoc, ← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left hd.le hB).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only) hε.le

/-- The normal component is zero against every word in front of the plane. -/
theorem front_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hap : Approximates (Window.regular hν hS h) h.reconstruction) (hD : Neutral K Δ D v)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y) (hp : ∀ k, 0 < y k 0) :
    D 0 n l 0 y = 0 := by
  obtain ⟨δ, hδ, hδy⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ < y k 0 := by
    have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, δ < y k 0 :=
      eventually_all.mpr fun k => nhdsWithin_le_nhds (Iio_mem_nhds (hp k))
    obtain ⟨δ, h₁, h₂⟩ := (he.and self_mem_nhdsWithin).exists
    exact ⟨δ, h₂, h₁⟩
  let U : Set (Point 2) := {y | δ < y 0}
  let hm := (Window.regular hν hS h).products
  let r : Spacing := ⟨δ, hδ⟩
  let g (u : Config 2 n) := D 0 n l 0 u
  have hfree {u : Config 2 n} (h₁ : Function.Injective u) (h₂ : ∀ k, u k ∈ U) :
      Free (0 : Point 2) u := ⟨h₁, fun k h₀ => by
    have := h₂ k
    rw [h₀] at this
    exact absurd (this : δ < (0 : Point 2) 0) (not_lt.mpr hδ.le)⟩
  by_contra hne
  have hq : 0 < g y * g y := mul_self_pos.mpr hne
  have hnear : ∀ᶠ u in 𝓝 y, (Function.Injective u ∧ ∀ k, u k ∈ U) ∧ 0 < g u * g y := by
    have h₀ : ∀ᶠ u : Config 2 n in 𝓝 y, Function.Injective u :=
      (Stress.Fixed.Construction.isOpen_injective_config n).mem_nhds hy
    have h₁ : ∀ᶠ u : Config 2 n in 𝓝 y, Function.Injective u ∧ ∀ k, u k ∈ U :=
      h₀.and
        (eventually_all.mpr fun k => (continuous_apply k).continuousAt.eventually
          ((half_open δ).mem_nhds (hδy k)))
    have h₂ : ContinuousAt g y := by
      have hc := (hD.continuous 0 n l).continuousAt
        ((free_open n).mem_nhds (show ((0 : Point 2), y) ∈ _ from hfree hy hδy))
      exact ContinuousAt.comp (f := fun u : Config 2 n => ((0 : Point 2), u)) hc
        (continuousAt_const.prodMk continuousAt_id)
    exact h₁.and ((h₂.mul continuousAt_const).eventually_const_lt hq)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hb (k : Fin n) := exists_plateau (isCompact_singleton (x := y k)) Metric.isOpen_ball
    (Set.singleton_subset_iff.mpr (Metric.mem_ball_self (x := y k) hε))
  choose f hf hs hf₀ _ hf₁ using hb
  let a : Block := ⟨n, l, f⟩
  have hin {u : Config 2 n} (hu : ∀ k, u k ∈ tsupport ⇑(f k)) : dist u y < ε :=
    (dist_pi_lt_iff hε).mpr fun k => hs k (hu k)
  have ha : Within U a := fun k => ⟨hf k, fun x hx => by
    have hu : dist (Function.update y k x) y < ε := (dist_pi_lt_iff hε).mpr fun i => by
      by_cases hi : i = k
      · subst i
        rw [Function.update_self]
        exact hs k hx
      · rw [Function.update_of_ne hi, dist_self]
        exact hε
    simpa using (hball hu).1.2 k⟩
  have hd : Apart a := fun i j hij => Set.disjoint_left.mpr fun x hi hj => by
    have hu : dist (Function.update (Function.update y i x) j x) y < ε :=
      (dist_pi_lt_iff hε).mpr fun k => by
        by_cases hk : k = j
        · subst k
          rw [Function.update_self]
          exact hs j hj
        by_cases hk' : k = i
        · subst k
          rw [Function.update_of_ne hk, Function.update_self]
          exact hs i hi
        · rw [Function.update_of_ne hk, Function.update_of_ne hk', dist_self]
          exact hε
    refine hij ((hball hu).1.1 ?_)
    rw [Function.update_self, Function.update_of_ne hij, Function.update_self]
  have h₀ : (0 : Point 2) ∈ clear U r := half_clear (by simp [r])
  have hz : (∫ u : Config 2 n, mass f u * g u) = 0 := by
    have hv := block_zero hν hS h ht hap hD hδ ha (r := r) le_rfl
    rw [value_eq hm (v 0) (mem_outer hm Δ (raw_mem hm ha) h₀),
      reading_apart hν hS h hm hD 0 (ha.mono h₀) hd _ rfl] at hv
    exact hv
  have hc : Continuous fun u : Config 2 n => mass f u * g u := by
    have hh := integrand_continuous (r := r) hD 0 ha hd
    exact continuousOn_univ.mp (hh.comp (f := fun u : Config 2 n => ((0 : Point 2), u))
      (by fun_prop) fun u _ => ⟨h₀, Set.mem_univ u⟩)
  have hm₀ (u : Config 2 n) : 0 ≤ mass f u := Finset.prod_nonneg fun k _ => hf₀ k (u k)
  have hsupp : HasCompactSupport fun u : Config 2 n => mass f u * g u :=
    HasCompactSupport.intro (box_compact ha) fun u hu => by
      by_contra h₁
      exact hu fun k => mass_support (a := a) (left_ne_zero_of_mul h₁) k
  have hpos : 0 < ∫ u : Config 2 n, mass f u * g u * g y := by
    refine (hc.mul continuous_const).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hsupp.mul_right (fun u => ?_) (x := y) ?_
    · by_cases h₁ : mass f u = 0
      · simp [h₁]
      · rw [mul_assoc]
        exact mul_nonneg (hm₀ u) (hball (hin fun k => mass_support (a := a) h₁ k)).2.le
    · have h₁ : mass f y = 1 := Finset.prod_eq_one fun k _ => by
        have := (hf₁ k)
        rw [nhdsSet_singleton] at this
        exact this.self_of_nhds
      rw [h₁, one_mul]
      exact hq.ne'
  rw [integral_mul_const, hz, zero_mul] at hpos
  exact hpos.false

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end

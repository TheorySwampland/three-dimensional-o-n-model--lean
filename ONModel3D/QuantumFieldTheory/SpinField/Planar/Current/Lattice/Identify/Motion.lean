module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample

/-!
# Scale and mirror symmetry of a bond limit

The exact energy two fixes the scaling of the limit kernel at every
configuration. A lattice reflection reverses the bond along its own
axis, and the shift by one lattice unit disappears in the limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Stress.Geometry
open Stress (magneticExtension magneticExtension_conformal magneticExtension_spin)
open Stress.Insertion.Radial (flow_symm boundedOrbit UnitRadius)
open Stress.Shear.Positive (outside)
open Current.Lattice.Bound (IsLimit)
open Current.Lattice.Unique (Free flip)
open Current.Assembly (bond_det)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ t : ℝ} {α : ℕ → Spacing} {G : Mixed}
    {n : ℕ} {i j : Fin 3} {x : Point 2} {y : Config 2 n}

theorem free_injective (h : Free x y) : Function.Injective (Fin.cons x y : Config 2 (n + 1)) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => h.2 k hk, h.1⟩

/-- Distinct points away from the origin form a connected set. -/
theorem free_preconnected (n : ℕ) : IsPreconnected {y : Config 2 n | Free 0 y} := by
  have he : {y : Config 2 n | Free 0 y} =
      (fun (x : Config 2 (n + 1)) k => x k.succ - x 0) '' {x | Function.Injective x} := by
    ext y
    constructor
    · intro hy
      refine ⟨Fin.cons 0 y, free_injective hy, ?_⟩
      funext k
      simp
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun j k hjk => Fin.succ_injective _ (hx (sub_left_injective hjk)),
        fun k => sub_ne_zero.mpr fun h => Fin.succ_ne_zero k (hx h)⟩
  rw [he]
  exact (UniqueCFT.isPreconnected_distinct_config (n + 1)).image _
    (continuous_pi fun k => by fun_prop).continuousOn

theorem free_analytic (hG : IsLimit ν z α G) (i : Fin 3) (l : Fin n → Fin 2) (hy : Free 0 y) :
    AnalyticAt ℝ (fun u : Config 2 n => G (n + 1) (single_label i l) (Fin.cons 0 u)) y := by
  have hc : AnalyticAt ℝ (fun u : Config 2 n => (Fin.cons 0 u : Config 2 (n + 1))) y := by
    refine AnalyticAt.pi (Fin.cases ?_ fun k => ?_)
    · simp only [Fin.cons_zero]
      exact analyticAt_const
    · simp only [Fin.cons_succ]
      exact (ContinuousLinearMap.proj k : Config 2 n →L[ℝ] Point 2).analyticAt y
  exact (hG.analytic _ _ _ (free_injective hy)).comp
    (f := fun u : Config 2 n => (Fin.cons 0 u : Config 2 (n + 1))) hc

theorem limit_translate (hν : IsFreeBoundaryState betaChi ν) (hα : Vanishing α)
    (hG : IsLimit ν z α G) (l : Fin (n + 1) → Label) (h : Free x y) (w : Point 2) :
    G (n + 1) l (Fin.cons (x + w) fun k => y k + w) = G (n + 1) l (Fin.cons x y) := by
  have he : (Fin.cons (x + w) fun k => y k + w : Config 2 (n + 1)) =
      fun j => w + (Fin.cons x y : Config 2 (n + 1)) j := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact add_comm _ _
    · exact add_comm _ _
  rw [he]
  exact limit_shift hν hα hG l (free_injective h) w

theorem free_smul (h : Free (0 : Point 2) y) (ht : 0 < t) : Free 0 (t • y) :=
  ⟨fun _ _ hjk => h.1 (smul_right_injective _ ht.ne' hjk), fun k => smul_ne_zero ht.ne' (h.2 k)⟩

/-- Scale covariance of a bond limit around the bond. -/
theorem limit_scale (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hT : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (hα : Vanishing α) (hG : IsLimit ν z α G) (i : Fin 3)
    (l : Fin n → Fin 2) (hy : Free 0 y) (ht : 0 < t) :
    G (n + 1) (single_label i l) (Fin.cons 0 (t • y)) =
      t ^ (-(2 + n * Δ)) * G (n + 1) (single_label i l) (Fin.cons 0 y) := by
  let F (u : Config 2 n) := G (n + 1) (single_label i l) (Fin.cons 0 u)
  have hk := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hk
  obtain ⟨v, hv, hr⟩ := exists_vector hν hS h hT hc hα hG i
  have h₁ (s : ℝ) (hs : 1 ≤ s) (u : Config 2 n) (hu : Free 0 u) :
      F (s • u) = s ^ (-(2 + n * Δ)) * F u := by
    have hs₀ : 0 < s := one_pos.trans_le hs
    have hu' : UnitRadius s⁻¹ := ⟨inv_pos.mpr hs₀, inv_le_one_of_one_le₀ hs⟩
    have ho (u : Config 2 n) (hu : u ∈ Outer n) : F (s • u) = s ^ (-(2 + n * Δ)) * F u := by
      have h₂ := flow_outside hk hb hu' l hu
      have h₃ := congrArg (fun q => ⟪v, q⟫) h₂
      rw [← flow_symm hk hb hu', hv _ hu', real_inner_smul_left, real_inner_smul_right, hr _ _ _ hu,
        hr _ _ _ (outer_scale hu hu'), inv_inv] at h₃
      change s⁻¹ ^ (2 : ℝ) * F u = (s⁻¹ ^ (-Δ)) ^ n * F (s • u) at h₃
      have hp : 0 < (s ^ Δ) ^ n := pow_pos (Real.rpow_pos_of_pos hs₀ _) _
      have e₁ : (s⁻¹ ^ (-Δ)) ^ n = (s ^ Δ) ^ n := by
        rw [Real.inv_rpow hs₀.le, ← Real.rpow_neg hs₀.le, neg_neg]
      have e₂ : s ^ (-(2 + n * Δ)) = s⁻¹ ^ (2 : ℝ) * ((s ^ Δ) ^ n)⁻¹ := by
        rw [Real.inv_rpow hs₀.le, ← Real.rpow_neg hs₀.le, ← Real.rpow_mul_natCast hs₀.le,
          ← Real.rpow_neg hs₀.le, ← Real.rpow_add hs₀]
        congr 1
        ring
      rw [e₁] at h₃
      rw [e₂, mul_right_comm, h₃]
      field_simp
    obtain ⟨p, hp, -⟩ := exists_upward n
    have hp' : Free 0 p := ⟨hp.1, outer_nonzero hp⟩
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (f := fun u => F (s • u)) (g := fun u => s ^ (-(2 + n * Δ)) * F u)
      (fun u hu => ?_) (fun u hu => analyticAt_const.mul (free_analytic hG i l hu))
      (free_preconnected n) hp' ?_ hu
    · exact (free_analytic hG i l (free_smul hu hs₀)).comp (f := fun u : Config 2 n => s • u)
        ((s • ContinuousLinearMap.id ℝ (Config 2 n)).analyticAt u)
    · filter_upwards [(outer_open n).mem_nhds hp] with u hu using ho u hu
  rcases le_total 1 t with h₂ | h₂
  · exact h₁ t h₂ y hy
  · have h₃ := h₁ t⁻¹ ((one_le_inv₀ ht).mpr h₂) (t • y) (free_smul hy ht)
    rw [inv_smul_smul₀ ht.ne', Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg] at h₃
    change F (t • y) = t ^ (-(2 + n * Δ)) * F y
    rw [h₃, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The site of a reflected bond. -/
def turned (i j : Fin 3) (p : Site) : Site :=
  axisReflection j 0 p - if i = j then Pi.single j 1 else 0

theorem bond_mirror (i j : Fin 3) (p : Site) (σ : SpinConfiguration 2) :
    Current.bond betaChi i p (σ ∘ axisReflection j 0) =
      (if i = j then -1 else 1) * Current.bond betaChi i (turned i j p) σ := by
  rw [bond_det, bond_det]
  by_cases h : i = j
  · subst j
    have h₁ : axisReflection i 0 (p + Pi.single i 1) = turned i i p := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [axisReflection, turned]
        ring
      · simp [axisReflection, turned, hk]
    have h₂ : turned i i p + Pi.single i 1 = axisReflection i 0 p := by simp [turned]
    simp only [Function.comp_apply, h₁, h₂, ite_true]
    ring
  · have h₁ : axisReflection j 0 (p + Pi.single i 1) = turned i j p + Pi.single i 1 := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [axisReflection, turned, h, Ne.symm h]
      · simp [axisReflection, turned, h, hk]
    have h₂ : turned i j p = axisReflection j 0 p := by simp [turned, h]
    simp only [Function.comp_apply, h₁, h₂, h, ite_false, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end

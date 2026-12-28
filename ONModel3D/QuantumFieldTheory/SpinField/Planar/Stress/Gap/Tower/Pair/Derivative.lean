module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Secant.Identify

/-!
# Detecting degree by a matching left representative

It suffices to test the alternative representative against the
physical reflection of the original source. Positivity charges its
full mirror square to the mirror square of the alternative.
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

variable {P : System ν z n E} {x y : E} {v w : Point 2}

open Grading

theorem form_diff_le (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hx : DependsOn X (box t : Set Site)) (hy : DependsOn Y (box t : Set Site)) :
    2 * form ν t X Y - form ν t Y Y ≤ form ν t X X := by
  let Z := X + (-1 : ℝ) • Y
  have hz : DependsOn Z (box t : Set Site) :=
    fun _ _ h => by simp only [Z, Pi.add_apply, Pi.smul_apply, hx h, hy h]
  have hw : 0 ≤ form ν t Z Z := by
    rw [form_sq hν (hX.add (hY.smul (-1))) hz le_rfl]
    exact sq_nonneg _
  have h₁ := hY.smul (-1)
  unfold Z at hw
  rw [form_add ν _ hX h₁ (hX.add h₁), form_comm hν _ hX (hX.add h₁),
    form_add ν _ hX h₁ hX, form_smul, form_smul, form_comm hν _ hY (hX.add h₁),
    form_add ν _ hX h₁ hY, form_smul, form_comm hν _ hY hX] at hw
  linarith

theorem test_power (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      test ν n V.X V.X r j ≤ C * r ^ (-2*p) := by
  obtain ⟨A, hA, ha⟩ := hd
  obtain ⟨D, hD, hw⟩ := Shell.mirror_bound_of_twist hν ht
  have hscale : Tendsto (fun r : ℝ => r/32) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_div] using!
        (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const 32
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos hr (by norm_num)
  refine ⟨(D * A * (32:ℝ) ^ p)^2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hscale.eventually ha] with r hr' hb
  have hr : 0 < r := hr'
  have hp : 0 < r/32 := by positivity
  have h₁ := (PointSource.fraction_limit hn hp).const_mul 8
  have h₂ := PointSource.fraction_limit hn (half_pos hr)
  filter_upwards [hb, V.support_fraction hp, (fraction_grows hn hp).eventually_gt_atTop 0,
    h₁.eventually_lt h₂ (by linarith)] with j hj hx hk hg
  have hs : 8 * ⌊r/32 * n j⌋₊ < ⌊r/2 * n j⌋₊ := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply (mul_lt_mul_iff_right₀ (mesh (n j)).property).mp
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
    exact hg
  have hX := Displacement.inBox_bounded ν (V.bounded j) (dependsOn_box_mono hx (V.support j))
  have he := hw _ hk _ hX.measurable hX.memLp hX.dependsOn _ hs
  rw [test, form_sq hν (V.bounded j) (V.support j) (hx.trans (by omega))]
  refine (pow_le_pow_left₀ (mirror_nonneg ..)
    (he.trans (mul_le_mul_of_nonneg_left hj hD.le)) 2).trans_eq ?_
  rw [Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 32),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 32), div_inv_eq_mul,
    show -2 * p = -p + -p by ring, Real.rpow_add hr]
  ring

theorem System.match_degree (P : System ν z n E) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p)
    (h : ∀ u : ℝ, 0 < u → Tendsto (test ν n V.X (P.source x).X u) atTop
      (𝓝 (P.plane u x x))) : x ∈ P.space p := by
  rw [P.degree_iff ht hn]
  obtain ⟨C, hc⟩ := test_power P.free ht hn hd
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hc] with u hu hh
  have hl := ((h u hu).const_mul 2).sub (P.plane_tendsto hu x x)
  rw [two_mul, add_sub_cancel_right] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [hh, V.support_fraction (half_pos hu),
    (P.source x).support_fraction (half_pos hu)] with j hj h₁ h₂
  exact (form_diff_le P.free (V.bounded j) ((P.source x).bounded j)
    (dependsOn_box_mono h₁ (V.support j)) (dependsOn_box_mono h₂ ((P.source x).support j))).trans hj

/-! ## Differentiating a separated displacement -/

namespace Readings

variable (R : Readings P)

theorem relative (x y : E) {z : Config 2 2} (hz : Function.Injective z) :
    R.H 2 ![x,y] z = R.pair (z 1 - z 0) x y := by
  let w := fun j => Stencil.site (mesh (n j)) ∘ z
  have hw : Tendsto (fun j => position (mesh (n j)) ∘ w j) atTop (𝓝 z) :=
    Compact.representatives (mesh_vanishing.comp R.growing) z
  have hs : Tendsto (fun j => position (mesh (n j)) (w j 1 - w j 0)) atTop
      (𝓝 (z 1 - z 0)) := by
    simp only [position_pair]
    exact (tendsto_pi_nhds.mp hw 1).sub (tendsto_pi_nhds.mp hw 0)
  have hn := sub_ne_zero.mpr (hz.ne (show (1:Fin 2) ≠ 0 by decide))
  refine tendsto_nhds_unique (R.joint.tendsto ![x,y] hz hw)
    ((R.moving x y hn hs).congr fun j => ?_)
  simp only [PointSource.reading, Transfer.productWord, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mixed]
  rfl

theorem relative_derivative (x y : E) (hv : v ≠ 0) (i : Fin 3) :
    fderiv ℝ (R.H 2 ![x,y]) ![0,v] (Difference.tangent (0,i)) =
      -fderiv ℝ (fun w => R.pair w x y) v (axis i) := by
  let S : Config 2 2 →L[ℝ] Point 2 :=
    (ContinuousLinearMap.proj (1 : Fin 2) : Config 2 2 →L[ℝ] Point 2) -
      (ContinuousLinearMap.proj (0 : Fin 2) : Config 2 2 →L[ℝ] Point 2)
  have h₀ : S ![0,v] = v := sub_zero v
  have h₁ : S (Difference.tangent (0,i)) = -axis i := by
    simp [S, Difference.tangent, axis]
  have hi : Function.Injective (![0,v] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hv.symm
  have he : R.H 2 ![x,y] =ᶠ[𝓝 ![0,v]] (fun w => R.pair w x y) ∘ S :=
    (eventually_mem_set.mpr ((isOpen_injective_config 2).mem_nhds hi)).mono fun _ h =>
      R.relative x y h
  have hd : DifferentiableAt ℝ (fun w => R.pair w x y) (S ![0,v]) := by
    rw [h₀]
    exact (R.pair_analytic x y hv).differentiableAt
  rw [he.fderiv_eq, fderiv_comp _ hd S.differentiableAt,
    S.fderiv, ContinuousLinearMap.comp_apply, h₀, h₁, map_neg]

theorem secant_limit {i : Fin 3} (h : Secant.Represents (P.source x) U i)
    (y : E) (hv : v ≠ 0) {b : ℕ → Site}
    (hb : Tendsto (fun j => position (mesh (n j)) (b j)) atTop (𝓝 v)) :
    Tendsto (fun j => mixed ν (U.X j) ((P.source y).X j) 0 (b j)) atTop
      (𝓝 (-fderiv ℝ (fun w => R.pair w x y) v (axis i))) := by
  obtain ⟨r, hr, hr₀, he⟩ := h
  let q : Fin 2 × Fin 3 := (0,i)
  let l := (![x,y] : Fin 2 → E)
  let w := fun j => (![0,b j] : Fin 2 → Site)
  let z₀ := (![0,v] : Config 2 2)
  have hy : Function.Injective z₀ := Matrix.injective_pair_iff_ne.mpr hv.symm
  have hw : Tendsto (fun j => position (mesh (n j)) ∘ w j) atTop (𝓝 z₀) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    fin_cases k
    · change Tendsto (fun j => position (mesh (n j)) 0) atTop (𝓝 0)
      simp only [position_origin]
      exact tendsto_const_nhds
    exact hb
  choose p hp using P.degree
  have hh := (PointSource.reading_charts P.free R.twist R.growing hp l).locallyBounded
    (mesh_vanishing.comp R.growing) [q,q]
  have h₁ := R.joint.converges tendsto_id l [q] w z₀ hy hw
  rw [one_mul] at h₁
  rw [← R.relative_derivative x y hv i]
  refine (Secant.secant_limit hr hr₀ hh hy hw h₁).congr' ?_
  filter_upwards [he] with j hj
  have hd := Secant.word_diff ν (mesh (n j)) (X := fun a => (P.source (l a)).X j)
    (Y := ![U.X j, (P.source y).X j]) (fun a => (P.source (l a)).bounded j) 0 i (r j)
    hj (fun a hne => by fin_cases a; exact (hne rfl).elim; rfl) (w j)
  refine hd.symm.trans ?_
  simp only [Transfer.productWord, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mixed, w]
  rfl

/-- A label represents the derivative in the displacement convention. -/
def Derivative (i : Fin 3) (x z : E) : Prop :=
  ∀ v : Point 2, v ≠ 0 → ∀ y : E,
    fderiv ℝ (fun w => R.pair w x y) v (axis i) = R.pair v z y

theorem derivative_of_secant {i : Fin 3} (h : Secant.Represents (P.source x) (P.source y) i) :
    R.Derivative i x (-y) := by
  intro v hv w
  have he : -fderiv ℝ (fun u => R.pair u x w) v (axis i) = R.pair v y w :=
    tendsto_nhds_unique (R.secant_limit h w hv (R.sampling v)) (R.sample y w hv)
  rw [map_neg, LinearMap.neg_apply, ← he, neg_neg]

variable {R} {i : Fin 3} {x' y' : E}

theorem Derivative.add (hx : R.Derivative i x x') (hy : R.Derivative i y y') :
    R.Derivative i (x+y) (x'+y') := by
  intro v hv z
  simp only [map_add, LinearMap.add_apply]
  rw [fderiv_fun_add (R.pair_analytic x z hv).differentiableAt
      (R.pair_analytic y z hv).differentiableAt, add_apply, hx _ hv, hy _ hv]

theorem Derivative.smul (hx : R.Derivative i x x') (c : ℝ) :
    R.Derivative i (c • x) (c • x') := by
  intro v hv z
  simp only [map_smul, LinearMap.smul_apply]
  change fderiv ℝ (c • fun u => R.pair u x z) v (axis i) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, hx _ hv]

theorem derivative_zero (R : Readings P) (i : Fin 3) : R.Derivative i 0 0 := by
  intro v hv z
  simp

theorem Derivative.degree (h : R.Derivative i x y) (A : Symmetry P) (hx : x ∈ P.space p) :
    y ∈ P.space (p+1) := by
  obtain ⟨U, _, hd, _, hs⟩ := Secant.exists_secant P.free R.twist R.growing
    (P.mem_space.mp hx) (P.singlet x) (P.invisible x) i
  refine P.match_degree R.twist R.growing (hd.smul (-1)) fun u hu => ?_
  have hv : PointSource.image (u/2) = u • axis 2 := by
    rw [PointSource.image, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hm := R.secant_limit hs (A.act (Motion.coord 2) y)
    (PointSource.image_ne (half_pos hu)) (twice_limit R.growing (half_pos hu))
  rw [h _ (PointSource.image_ne (half_pos hu)), hv, R.pair_axis A hu, A.value] at hm
  have hl := hm.const_mul (-1)
  rw [neg_one_mul, neg_neg] at hl
  refine hl.congr fun j => ?_
  change _ = form ν _ ((-1:ℝ) • U.X j) ((P.source y).X j)
  rw [form_smul, form_mixed]
  have he : (Motion.coord 2).act (P.source y).X j = flip ((P.source y).X j) := by
    funext σ
    rw [Motion.act_apply, Motion.coord_index]
    rfl
  rw [he]

end Readings

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end

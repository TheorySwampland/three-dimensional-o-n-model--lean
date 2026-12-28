module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Extract

/-! Uniform bounds on the cost of testing a finite chain. The geometric
coefficient is bounded on a fixed physical ball. The derivative
comparison uses six powers of the joint table size and the fourth
root of the posterior distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Matrix Posterior
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

section Motion

variable {u : Test} {D C h : ℝ}

theorem cut_bound (hc : ∀ x, ‖u.stream x‖ ≤ C) (hC : 0 ≤ C) (x y : Point 2) :
    |Flux.cutLine u.stream x y| ≤ C := by
  unfold Flux.cutLine
  split
  next he =>
    have hd : |(y-x) 2| ≤ 1 := by
      refine (Chain.coord (y-x) 2).trans ?_
      rw [norm_sub_rev]
      exact (Collision.norm_le_radius _).trans he
    unfold Flux.line
    refine Flux.integral_le fun t _ => ?_
    rw [abs_mul, ← Real.norm_eq_abs (u.stream _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans (hc _)
  next => simpa only [abs_zero] using hC

theorem motion_bound (u : Test) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ Chain.LocalBound (Probe.motion u) (Flux.boundary u.stream) 0 D C 0 := by
  let v := Flux.field (velocity u.stream)
  have hv : ContDiff ℝ ∞ v := Flux.field_smooth _
  have hs : HasCompactSupport v := Flux.field_compact (velocity_compact u.compact_stream)
  obtain ⟨U, hU⟩ := u.compact_stream.exists_bound_of_continuous u.stream.continuous
  obtain ⟨V, hV⟩ := hs.exists_bound_of_continuous hv.continuous
  obtain ⟨K, hK⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hv.continuous_fderiv (by simp))
  let C := 3*|U| + |V| + (2*D+1)*|K| + 1
  have hC : 0 < C := by unfold C; positivity
  have hw (x : Point 2) : ‖Flux.angular (fderiv ℝ v x)‖ ≤ |K| :=
    (Flux.angular_norm _).trans ((hK x).trans (le_abs_self _))
  have hu (x y : Point 2) : |Flux.cutLine u.stream x y| ≤ |U| :=
    cut_bound (fun t => (hU t).trans (le_abs_self _)) (abs_nonneg _) x y
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro x _
    rw [pow_zero, mul_one]
    apply (hw x).trans
    unfold C
    nlinarith [abs_nonneg U, abs_nonneg V, abs_nonneg K]
  · intro x hx
    rw [sub_zero] at hx
    rw [Nat.zero_add, pow_one, map_zero,
      show (0 : Point 2 →ₗ[ℝ] Point 2) ((Probe.motion u x).2) = 0 from rfl, add_zero]
    change ‖v x - x ⨯₃ Flux.angular (fderiv ℝ v x)‖ ≤ C * D
    refine (norm_sub_le _ _).trans ((add_le_add (hV x) (Chain.cross_bound x _)).trans ?_)
    have hp := (mul_le_mul (mul_le_mul_of_nonneg_left hx zero_le_two) (hw x)
      (norm_nonneg _) (by positivity))
    refine le_trans ?_ (le_mul_of_one_le_right hC.le hD)
    unfold C
    linarith [abs_nonneg U, le_abs_self V, abs_nonneg K]
  · intro x y z _ _ _
    refine le_trans ?_ (le_mul_of_one_le_right hC.le (one_le_pow₀ hD))
    unfold Flux.boundary Chain.edgeFlux C
    have he := abs_add_le (Flux.cutLine u.stream y z - Flux.cutLine u.stream x z)
      (Flux.cutLine u.stream x y)
    nlinarith [abs_sub (Flux.cutLine u.stream y z) (Flux.cutLine u.stream x z),
      hu x y, hu y z, hu x z, abs_nonneg V, abs_nonneg K]

theorem weight_bound (hu : Chain.LocalBound (Probe.motion u) (Flux.boundary u.stream) 0 D C 0)
    (hC : 0 < C) (hD : 1 ≤ D) (hh : 0 < h) (hs : h ≤ 1)
    {I : Type} {T : Grid.Table I} (ht : ∀ i, ‖T.pos i‖ ≤ D)
    {n : ℕ} (hn : n ≤ 3) (i : Fin n → I) (d : Fin n → Posterior.Axis) :
    |Probe.physicalWeight T u h i d| ≤ h⁻¹ ^ 3 * (50000 * C * D ^ 3) := by
  have he := hu.coefficient hC.le (zero_le_one.trans hD) n
    (x := T.pos ∘ i) (fun j => by rw [sub_zero]; exact ht _) d
  have hd : Chain.steps d ≤ 3 :=
    (Finset.card_filter_le Finset.univ _).trans (by simpa using hn)
  rw [Probe.physicalWeight, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hh) _)]
  rw [Nat.zero_add] at he
  exact mul_le_mul (pow_le_pow_right₀ ((one_le_inv₀ hh).mpr hs) hd)
    (he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hd) (by positivity)))
    (abs_nonneg _) (by positivity)

end Motion

section Estimate

variable {I : Type} {ν : Grid.Law} {T : Grid.Table I} {a B h c : ℝ}
    {z : Spacing → Spacing} {b : Spacing} {x y : Point 2}

theorem mean_product (ht : Probe.Bounds ν h a B (Probe.extend T z b h c x y))
    (ha : 0 < a) (hB : 1 ≤ B) :
    |Probe.meanProduct ν z b h c x y| ≤ momentCost a B 2 := by
  let U := Probe.extend T z b h c x y
  have hm (j) : Integrable (fun σ => U.signal j σ ^ 2) ν.toMeasure ∧
      (∫ σ, U.signal j σ ^ 2 ∂ν.toMeasure) ≤ momentCost a B 2 := by
    simpa only [sq_abs] using (ht.signal j).abs_moment ha hB 2
  have hl := hm (Probe.leftLabel I)
  have hr := hm (Probe.rightLabel I)
  have he : Probe.meanProduct ν z b h c x y =
      ∫ σ, U.signal (Probe.leftLabel I) σ * U.signal (Probe.rightLabel I) σ ∂ν.toMeasure := by
    rw [Probe.meanProduct, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => (Probe.pure_eq T z b h c x y σ).symm)
  rw [he]
  refine (abs_integral_mul_le_sqrt hl.1 hr.1).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt hl.2) (Real.sqrt_le_sqrt hr.2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← sq, Real.sq_sqrt (momentCost_pos ha hB 2).le]

def coefficient (a B : ℝ) : ℝ :=
  Real.sqrt (Cluster.meanCost a B) *
    Real.sqrt (Real.sqrt (4 * mixedCost a B ^ 2 * Cluster.scaleCost a B) *
      Real.sqrt (((1 + momentCost a B 2) ^ 2)^2 * Cluster.scaleCost a B))

theorem coefficient_pos (ha : 0 < a) (hB : 1 ≤ B) : 0 < coefficient a B := by
  have hm := Cluster.meanCost_pos ha hB
  have hs := Cluster.scaleCost_pos ha hB
  have h₂ := momentCost_pos ha hB 2
  have h₃ := mixedCost_pos ha hB
  unfold coefficient
  positivity

private theorem sqrt_eight {X D : ℝ} (hx : 0 ≤ X) :
    Real.sqrt (X * D ^ 8) = Real.sqrt X * D ^ 4 := by
  rw [show D ^ 8 = (D^4)^2 by ring, Real.sqrt_mul hx, Real.sqrt_sq (by positivity)]

private theorem sqrt_pair (X Y D : ℝ) :
    Real.sqrt (Real.sqrt X * D ^ 4 * (Real.sqrt Y * D ^ 4)) =
      Real.sqrt (Real.sqrt X * Real.sqrt Y) * D ^ 4 := by
  rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

variable {J : Type} [Fintype I] [Fintype J] {D E t : ℝ}

theorem gapPrice_le (ha : 0 < a) (hB : 1 ≤ B)
    (hc : |c| ≤ momentCost a B 2) (he : t ≤ E)
    (hd : Grid.dimension I + Grid.dimension J ≤ D) :
    Probe.gapPrice I J a B c t ≤ coefficient a B * D ^ 6 * Real.sqrt (Real.sqrt E) := by
  have hm := Cluster.meanCost_pos ha hB
  have hs := Cluster.scaleCost_pos ha hB
  have h₂ := momentCost_pos ha hB 2
  have hi := Grid.dimension_pos I
  have hj := Grid.dimension_pos J
  have h₁ : Grid.dimension I ≤ D := (le_add_of_nonneg_right hj.le).trans hd
  have h₃ : Grid.dimension J ≤ D := (le_add_of_nonneg_left hi.le).trans hd
  have hp : Mesh.Root.Trim.meanPrice I J a B t ≤
      Cluster.meanCost a B * D ^ 4 * Real.sqrt E := by
    unfold Mesh.Root.Trim.meanPrice
    gcongr
  have hq : 2 * (Probe.mixedPrice a B I + Probe.mixedPrice a B J) ≤
      4 * mixedCost a B ^ 2 * Cluster.scaleCost a B * D ^ 8 := by
    let K := mixedCost a B ^ 2 * (Cluster.scaleCost a B * D ^ 8)
    have hi' : Probe.mixedPrice a B I ≤ K := by unfold Probe.mixedPrice K; gcongr
    have hj' : Probe.mixedPrice a B J ≤ K := by unfold Probe.mixedPrice K; gcongr
    exact (mul_le_mul_of_nonneg_left (add_le_add hi' hj') zero_le_two).trans_eq
      (by unfold K; ring)
  have hr : Probe.productPrice a B c I ≤
      ((1 + momentCost a B 2)^2)^2 * Cluster.scaleCost a B * D ^ 8 := by
    unfold Probe.productPrice
    rw [mul_assoc (((1 + momentCost a B 2)^2)^2)]
    gcongr
  unfold Probe.gapPrice
  refine (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt
    (mul_le_mul (Real.sqrt_le_sqrt hq) (Real.sqrt_le_sqrt hr)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_eight (by positivity), sqrt_eight (by positivity), sqrt_pair,
    Real.sqrt_mul (by positivity : 0 ≤ Cluster.meanCost a B * D ^ 4),
    Real.sqrt_mul hm.le, show D^4 = (D^2)^2 by ring, Real.sqrt_sq (by positivity)]
  unfold coefficient
  ring

theorem farPrice_le (ha : 0 < a) (hB : 1 ≤ B)
    (hc : |c| ≤ momentCost a B 2) (he : t ≤ E)
    (hd : Grid.dimension I + Grid.dimension I ≤ D) :
    Probe.farPrice I a B c t ≤ coefficient a B * D ^ 6 * Real.sqrt (Real.sqrt E) := by
  have hs := Cluster.scaleCost_pos ha hB
  have hi : 0 ≤ Probe.mixedPrice a B I := by unfold Probe.mixedPrice; positivity
  refine le_trans ?_ (gapPrice_le ha hB hc he hd)
  unfold Probe.farPrice Probe.gapPrice
  gcongr
  linarith

end Estimate

section Count

open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {D E : ℝ}

theorem card_le_dimension (I : Type) [Fintype I] :
    (Fintype.card I : ℝ) ≤ Grid.dimension I := by
  simp only [Grid.dimension, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

theorem dimension_le (e : J ↪ I) : Grid.dimension J ≤ Grid.dimension I := by
  have he := Fintype.card_le_of_injective e e.injective
  simp only [Grid.dimension, Fintype.card_prod]
  gcongr

theorem sum_uniform {f : I → ℝ} (h : ∀ i, f i ≤ E) :
    (∑ i, f i) ≤ (Fintype.card I : ℝ) * E := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem axis_sum {f : (Fin n → Axis) → ℝ}
    (hn : n ≤ 3) (hE : 0 ≤ E) (hf : ∀ i, f i ≤ E) :
    (∑ i, f i) ≤ 216 * E := by
  have hs := sum_uniform hf
  have ha : Fintype.card Axis = 6 := by simp [Axis]
  rw [Fintype.card_fun, Fintype.card_fin, ha, Nat.cast_pow, Nat.cast_ofNat] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hn).trans_eq (by norm_num)) hE)

theorem position_sum {f : (Fin n → I) → ℝ} (hn : n ≤ 3)
    (hd : Grid.dimension I ≤ D) (hE : 0 ≤ E) (hf : ∀ i, f i ≤ 216 * E) :
    ((n.factorial : ℝ)⁻¹ * ∑ i, f i) ≤ D^3 * (216 * E) := by
  have hD := (Grid.one_le_dimension I).trans hd
  have hs := sum_uniform hf
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hs
  have hp := (pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card I))
    ((card_le_dimension I).trans hd) n).trans (pow_le_pow_right₀ hD hn)
  have hi : (n.factorial:ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.factorial_pos n))
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)).trans
    ((mul_le_of_le_one_left (by positivity) hi).trans (mul_le_mul_of_nonneg_right hp
      (by positivity)))

theorem weighted_sum {f : (Fin n → I) → (Fin n → Axis) → ℝ}
    {P : (Fin n → I) → Prop} (hn : n ≤ 3) (hd : Grid.dimension I ≤ D)
    (hE : 0 ≤ E) (hf : ∀ i, P i → ∀ d, f i d ≤ E) :
    ((n.factorial : ℝ)⁻¹ * ∑ i, if P i then ∑ d, f i d else 0) ≤ D^3 * (216*E) := by
  refine position_sum hn hd hE fun i => ?_
  split
  · exact axis_sum hn hE (hf i ‹_›)
  · positivity

end Count

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end

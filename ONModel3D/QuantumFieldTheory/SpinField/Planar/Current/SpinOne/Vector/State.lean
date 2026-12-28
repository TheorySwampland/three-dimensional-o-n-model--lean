module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Infinity

/-!
# The charge of one spin as a radial vector

The flux around a spin at the center, read on all exterior magnetic
words, is a bounded functional. Conservation and the dilation law make
it a vector whose energy is the magnetic dimension.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Stress Stress.Insertion
open Critical.Interaction hiding radius
open Stress.Geometry
open OrderedPhase.Newton (Sphere)
open Current.Insertion (radialPart)
open Stress.Insertion.Radial (Word UnitRadius energy energy_pos energy_eq size_scale flow_symm
  flow_vector inner_vector_ext vector_eq_state BoundedOrbit Eigen)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {J : VectorWord} {Δ C r t : ℝ} {n : ℕ}
  {x : Config 2 n} {a : Fin 2}

/-- A bounded functional on finite combinations of words is an inner product. -/
theorem represent (Λ : Word → ℝ)
    (h : ∀ f : Word →₀ ℝ, |f.sum fun b c => c * Λ b| ≤ C * ‖Radial.lift G Δ f‖) :
    ∃ χ : Radial.Space G Δ, ∀ b, ⟪χ, Radial.vector G Δ b⟫ = Λ b := by
  let T : Radial.Span G Δ →ₗ[ℝ] ℝ :=
    (Finsupp.linearCombination ℝ Λ).comp (Radial.wrap G Δ).symm.toLinearMap
  have hT (f : Radial.Span G Δ) : ‖T f‖ ≤ C * ‖f‖ := by
    have hf := h ((Radial.wrap G Δ).symm f)
    have hn : ‖Radial.lift G Δ ((Radial.wrap G Δ).symm f)‖ = ‖f‖ :=
      UniformSpace.Completion.norm_coe f
    rw [hn] at hf
    simpa only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.linearCombination_apply,
      smul_eq_mul, Real.norm_eq_abs] using hf
  let Φ := (T.mkContinuous C hT).fromCompletion
  refine ⟨(InnerProductSpace.toDual ℝ (Radial.Space G Δ)).symm Φ, fun b => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  change Φ ↑(Radial.wrap G Δ (.single b 1)) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  change T (Radial.wrap G Δ (.single b 1)) = _
  simp [T]

theorem conserved_word (hJ : IsVectorInsertion K Δ J) (hx : Function.Injective x)
    (l : Fin n → Fin 2) : Conserved (fun i u => J n l i u x) x where
  smooth i p hp := by
    have hi : Function.Injective (Fin.cons p x : Config 2 (n + 1)) :=
      Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => hp k hk.symm, hx⟩
    have ho : IsOpen {w : Point 2 × Config 2 n |
        Function.Injective (Fin.cons w.1 w.2 : Config 2 (n + 1))} :=
      (Fixed.Construction.isOpen_injective_config (n + 1)).preimage
        (continuous_fst.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_snd)
    exact (((hJ.smooth n l i).contDiffAt (ho.mem_nhds (x := (p, x)) hi)).comp p
      (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  divergence p hp := hJ.conserved n l p x
    (Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => hp k hk.symm, hx⟩)

/-- A spin at the center followed by the exterior positions. -/
def center (b : Word) : Config 2 (b.length + 1) := Fin.cons 0 b.outer

private theorem radius_origin : radius (0 : Point 2) = 0 := by simp [radius]

theorem center_injective (b : Word) : Function.Injective (center b) := by
  refine Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => ?_, b.outer_distinct⟩
  have h := b.outside k
  rw [hk, radius_origin] at h
  linarith

theorem center_avoids (b : Word) (hr : 0 < r) (hr' : r ≤ 1) : Avoids (center b) 0 r := by
  refine ⟨hr, fun k => ?_⟩
  rw [sub_zero]
  cases k using Fin.cases with
  | zero =>
    rw [center, Fin.cons_zero, radius_origin]
    exact hr.ne
  | succ k =>
    rw [center, Fin.cons_succ]
    exact (hr'.trans_lt (b.outside k)).ne'

theorem center_inside (b : Word) (hr : 0 < r) (hr' : r ≤ 1) (k : Fin (b.length + 1)) :
    radius (center b k - 0) < r ↔ k = 0 := by
  rw [sub_zero]
  cases k using Fin.cases with
  | zero => simp [center, radius_origin, hr]
  | succ k =>
    rw [center, Fin.cons_succ]
    simpa using (hr'.trans_lt (b.outside k)).le

/-- The current of a word with one central spin. -/
def wordCurrent (J : VectorWord) (a : Fin 2) (b : Word) : Fin 3 → Point 2 → ℝ :=
  fun i u => J (b.length + 1) (Fin.cons a b.label) i u (center b)

/-- The radial reading of the flux around the central spin. -/
def chargeReading (J : VectorWord) (Δ : ℝ) (a : Fin 2) (b : Word) : ℝ :=
  (b.scale Δ)⁻¹ * sphereFlux (wordCurrent J a b) 0 (1 / 2)

private theorem ray_radius (v : Sphere) :
    radius ((1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space)).ofLp = 1 / 2 :=
  radius_ray v (by norm_num)

private theorem integrand_integrable (hJ : IsVectorInsertion K Δ J) (a : Fin 2) (b : Word) :
    Integrable (fun v : Sphere => radialPart (wordCurrent J a b) 0
      ((1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space)))
      (volume : Measure OrderedPhase.Newton.Space).toSphere := by
  obtain ⟨w, hw, _, hd⟩ := (center_avoids b (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).gap
  have hs := (conserved_word hJ (center_injective b) (Fin.cons a b.label)).shell hd
  have hv : Continuous fun v : Sphere => ((1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space)).ofLp :=
    (PiLp.continuous_ofLp 2 _).comp (show Continuous fun v : Sphere =>
      (1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space) by fun_prop)
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  refine continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).mul ?_
  refine (hs i).comp_continuous (continuous_const.add hv) fun v => ?_
  change |radius (0 + ((1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space)).ofLp - 0) - 1 / 2| ≤ w
  rw [zero_add, sub_zero, ray_radius, sub_self, abs_zero]
  exact hw.le

/-- The flux inherits the bound of the inserted vector. -/
theorem reading_bound (hJ : IsVectorInsertion K Δ J) (a : Fin 2) :
    ∃ C : ℝ, ∀ f : Word →₀ ℝ, |f.sum fun b c => c * chargeReading J Δ a b| ≤
      C * ‖Radial.lift (magneticExtension K) Δ f‖ := by
  obtain ⟨C, hC⟩ := hJ.bounded
  let σ := (volume : Measure OrderedPhase.Newton.Space).toSphere
  refine ⟨1 / 2 * (3 / 2 * |C| * σ.real Set.univ), fun f => ?_⟩
  let N := ‖Radial.lift (magneticExtension K) Δ f‖
  have he : (f.sum fun b c => c * chargeReading J Δ a b) = -(1 / 2 * ∫ v : Sphere,
      ∑ b ∈ f.support, f b * ((b.scale Δ)⁻¹ * radialPart (wordCurrent J a b) 0
        ((1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space))) ∂σ) := by
    rw [integral_finsetSum _ fun b _ => ((integrand_integrable hJ a b).const_mul _).const_mul _,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    change f b * chargeReading J Δ a b = _
    rw [integral_const_mul, integral_const_mul, chargeReading, sphereFlux, OrderedPhase.Newton.angular]
    ring
  have hb (v : Sphere) : ‖∑ b ∈ f.support, f b * ((b.scale Δ)⁻¹ *
      radialPart (wordCurrent J a b) 0 ((1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space)))‖ ≤
      3 / 2 * |C| * N := by
    let u : Point 2 := ((1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space)).ofLp
    have hu : radius u = 1 / 2 := ray_radius v
    have hs : (∑ b ∈ f.support, f b * ((b.scale Δ)⁻¹ *
        radialPart (wordCurrent J a b) 0 ((1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space)))) =
        ∑ i, u i * f.sum fun b c => c * exterior J Δ a i u b := by
      simp only [radialPart, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
      rw [zero_add]
      change f b * ((b.scale Δ)⁻¹ * (u i * J _ _ i u (center b))) =
        u i * (f b * ((b.scale Δ)⁻¹ * J _ _ i u (center b)))
      ring
    rw [hs]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 / 2 * (|C| * N))
      fun i _ => ?_).trans (le_of_eq ?_))
    · rw [norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by norm_num)
      · exact (norm_le_pi_norm u i).trans ((Current.Insertion.radius_ge u).trans hu.le)
      · exact (hC a i u hu f).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    · simp
      ring
  rw [he, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const
    (.of_forall hb)) (by norm_num)).trans (le_of_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Norm

/-! # The exterior legs disappear after taking high powers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

open NonGaussian Threshold
open Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : H →L[ℂ] H} {v : H} {r d : ℝ}

private theorem tends (hd : 0 < d) (hr : d < r) (b : ℕ) :
    Tendsto (fun k : ℕ => d^(2*k) * outside d (2*k) b ^ b / (r^k)^2)
      atTop (𝓝 0) := by
  have hp : 0 < r := hd.trans hr
  have hq : 1 < (r/d)^2 := one_lt_pow₀ ((one_lt_div hd).mpr hr) (by decide)
  let L := 2 * ((b:ℝ)+3) * (1+d⁻¹)
  have hl : 0 < L := by unfold L; positivity
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt b hq).const_mul (L^b)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ ht
  · have ho : 0 < outside d (2*k) b := by unfold outside; positivity
    positivity
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : outside d (2*k) b ≤ L * k := by
    unfold outside L
    push_cast
    rw [mul_right_comm _ (1 + d⁻¹)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have h₀ : 0 ≤ outside d (2*k) b := by unfold outside; positivity
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hu b) (pow_nonneg hd.le _)) (sq_nonneg _)) ?_
  rw [mul_pow, div_pow, div_pow, pow_mul d 2 k, ← pow_mul r k 2, ← pow_mul r 2 k, Nat.mul_comm k 2]
  apply le_of_eq
  field_simp

private theorem decay (h : IsSelfAdjoint B) (hd : 0 < d) (hr : d < r)
    {b : ℕ} (hc : ∀ k : ℕ,
      ‖⟪v, (B^(2*k)) v⟫_ℂ‖ ≤ d^(2*k) * outside d (2*k) b ^ b) : Decays B r v := by
  have hp : 0 < r := hd.trans hr
  have he : Tendsto (fun k : ℕ => (‖(B^k) v‖ / r^k)^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) (tends hd hr b)
    rw [div_pow, ← even_power h v k]
    exact div_le_div_of_nonneg_right (hc k) (sq_nonneg _)
  have hb (k : ℕ) : Real.sqrt ((‖(B^k) v‖ / r^k)^2) = ‖(B^k) v‖ / r^k :=
    Real.sqrt_sq (by positivity)
  simpa only [Decays, hb, Real.sqrt_zero] using he.sqrt

variable {ν : Grid.Law} {t : Fin 3} {C : ℝ} {ι : Type*} {V : ι → H}
    {A : ℕ → H →L[ℂ] H}

/-- Whole-layer magnetic insertion, sandwiched between two blocks of
genuine transfer steps. The bound is uniform over all integer lengths. -/
theorem Realizes.norm_le (h : Realizes ν t V A) (hν : IsFreeBoundaryState betaChi ν)
    (hd : Dense (Submodule.span ℂ (Set.range V) : Set H))
    (hA : ∀ s, IsSelfAdjoint (A s)) (hC : 0 < C) (hr : Rows ν C) (s : ℕ) (hs : 1 ≤ s) :
    ‖A s‖ ≤ Real.sqrt (2*C) * Real.sqrt (boxDensity ν s) := by
  have hp := rate_pos hν hC hs
  rw [← Real.sqrt_mul (by positivity)]
  change ‖A s‖ ≤ rate ν C s
  refine norm_le_of_decay (hA s) hd hp.le (fun a r h' => ?_)
  obtain ⟨b, hb⟩ := h a
  refine decay (hA s) hp h' (b := b) (fun k => ?_)
  obtain ⟨l,x,hx,he⟩ := hb s k hs
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact hr.spin_bound hν hC hs hx l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch
end

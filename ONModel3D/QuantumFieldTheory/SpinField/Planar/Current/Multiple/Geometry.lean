module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Compact

/-!
# Exterior charts at small widths

The centers and spins have a fixed spacing. In the chart of one center,
all other ends lie in a fixed shell, and their spacing is comparable
with the smallest width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B q t a δ R : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]

/-- The center or spin to which an exterior point belongs. -/
private def base (i : C) : Rest C S i → C ⊕ S := Sum.elim (fun p => Sum.inl p.1.val) Sum.inr

/-- The displacement from this position. -/
private def shift (v : C → Point 2) (w : C → ℝ) (i : C) : Rest C S i → Point 2 :=
  Sum.elim (fun p => (sign p.2 * w p.1.val) • v p.1.val) fun _ => 0

omit [Fintype C] [Fintype S] in
private theorem chart_apply (q : ℝ) (v : C → Point 2) (w : C → ℝ) (i : C)
    (x : C ⊕ S → Point 2) (k : Rest C S i) :
    (frame S q i x + offset S q v w i) k = q • (x (base i k) + shift v w i k - x (Sum.inl i)) := by
  rw [frame_apply]
  rcases k with ⟨c, b⟩ | s
  · rfl
  · change q • (x (Sum.inr s) - x (Sum.inl i)) = q • (x (Sum.inr s) + 0 - x (Sum.inl i))
    rw [add_zero]

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

omit [Fintype C] [Fintype S] [DecidableEq C] in
private theorem shift_radius {v : C → Point 2} (hv : ∀ c, radius (v c) = 1) {w : C → ℝ} {i : C}
    (hδ : 0 < δ) (ha : 0 < a) (hw : ∀ c, c ≠ i → w c ∈ Set.Icc δ (2*a)) (k : Rest C S i) :
    radius (shift v w i k) ≤ 2*a := by
  rcases k with ⟨c, b⟩ | s
  · change radius ((sign b * w c.val) • v c.val) ≤ _
    rw [radius_line _ (hv _), abs_mul, sign_abs, one_mul,
      abs_of_pos (hδ.trans_le (hw _ c.2).1)]
    exact (hw _ c.2).2
  · change radius (0 : Point 2) ≤ _
    simp only [radius, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
    positivity

omit [Fintype C] [Fintype S] [DecidableEq C] in
private theorem base_ne (i : C) (k : Rest C S i) : base i k ≠ Sum.inl i := by
  rcases k with ⟨c, b⟩ | s
  · exact fun h => c.2 (Sum.inl_injective h)
  · exact Sum.inr_ne_inl

omit [Fintype C] [Fintype S] in
/-- The exterior points in the chart of one center. -/
theorem rest_shell {v : C → Point 2} (hv : ∀ c, radius (v c) = 1) {w : C → ℝ} {i : C}
    (hδ : 0 < δ) (hδa : δ ≤ a) (ha : a ≤ 1) (hw : ∀ c, c ≠ i → w c ∈ Set.Icc δ (2*a))
    {x : C ⊕ S → Point 2} (hx : Apart (32*a) x) (hR : ∀ k, radius (x k) ≤ R) :
    Shell (δ/(8*a)) ((8*a)⁻¹ * (2*R+2)) (frame S (8*a)⁻¹ i x + offset S (8*a)⁻¹ v w i) ∧
      ∀ k, 2 ≤ radius ((frame S (8*a)⁻¹ i x + offset S (8*a)⁻¹ v w i) k) := by
  have ha₀ := hδ.trans_le hδa
  have hq : 0 < (8*a)⁻¹ := by positivity
  have hs := shift_radius (S := S) hv hδ ha₀ hw
  have hlow (k : Rest C S i) : 30*a ≤ radius (x (base i k) + shift v w i k - x (Sum.inl i)) := by
    have h₁ := radius_triangle (x (base i k) + shift v w i k - x (Sum.inl i)) (-shift v w i k)
    rw [show x (base i k) + shift v w i k - x (Sum.inl i) + -shift v w i k =
      x (base i k) - x (Sum.inl i) by abel, radius_neg] at h₁
    linarith [hs k, hx _ _ (base_ne i k)]
  have h₂ (k : Rest C S i) :
      2 ≤ radius ((frame S (8*a)⁻¹ i x + offset S (8*a)⁻¹ v w i) k) := by
    rw [chart_apply, radius_smul hq.le, le_inv_mul_iff₀ (by positivity)]
    linarith [hlow k]
  refine ⟨⟨fun k m hkm => ?_, fun k => by linarith [h₂ k], fun k => ?_⟩, h₂⟩
  · rw [chart_apply, chart_apply, ← smul_sub, radius_smul hq.le, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    rw [show x (base i k) + shift v w i k - x (Sum.inl i) -
      (x (base i m) + shift v w i m - x (Sum.inl i)) =
      x (base i k) - x (base i m) + (shift v w i k - shift v w i m) by abel]
    by_cases hb : base i k = base i m
    · rw [hb, sub_self, zero_add]
      rcases k with ⟨c, b⟩ | s <;> rcases m with ⟨d, e⟩ | r
      · have hcd : c = d := Subtype.ext (Sum.inl_injective hb)
        subst hcd
        have hbe : b ≠ e := fun h => hkm (by rw [h])
        change δ ≤ radius ((sign b * w c.val) • v c.val - (sign e * w c.val) • v c.val)
        rw [← sub_smul, radius_line _ (hv _), ← sub_mul, abs_mul,
          abs_of_pos (hδ.trans_le (hw _ c.2).1)]
        have hn : |sign b - sign e| = 2 := by
          cases b <;> cases e <;> simp_all [sign] <;> norm_num
        rw [hn]
        linarith [(hw _ c.2).1]
      · exact absurd hb Sum.inl_ne_inr
      · exact absurd hb Sum.inr_ne_inl
      · exact absurd (congrArg Sum.inr (Sum.inr_injective hb)) hkm
    · have h₁ := radius_triangle (x (base i k) - x (base i m) + (shift v w i k - shift v w i m))
        (-(shift v w i k - shift v w i m))
      rw [add_neg_cancel_right, radius_neg] at h₁
      have h₃ := radius_triangle (shift v w i k) (-shift v w i m)
      rw [← sub_eq_add_neg, radius_neg] at h₃
      linarith [hx _ _ hb, hs k, hs m]
  · rw [chart_apply, radius_smul hq.le]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    have h₁ := radius_triangle (x (base i k) + shift v w i k) (-x (Sum.inl i))
    have h₃ := radius_triangle (x (base i k)) (shift v w i k)
    rw [← sub_eq_add_neg, radius_neg] at h₁
    linarith [hR (base i k), hR (Sum.inl i), hs k]

/-- One determinant costs at most one inverse power of its width. -/
theorem strength_bound (hΔ : 1/2 < Δ) (hΔ' : Δ < 1) (B : ℝ) (ha : 0 < a) (hδ : 0 < δ)
    (hδa : δ ≤ a) {h : ℝ} (hh : δ ≤ h) :
    |strength Δ B h| ≤ (16*a) ^ (2*Δ-2) / |8 * Real.pi * B| * (δ/(8*a))⁻¹ := by
  have hu : 0 < δ/(8*a) := by positivity
  have hu' : δ/(8*a) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hp : (2*h) ^ (2*Δ-2) ≤ (16*a) ^ (2*Δ-2) * (δ/(8*a))⁻¹ := by
    have he : 2*δ = 16*a * (δ/(8*a)) := by field_simp; norm_num
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2*δ) (by linarith)
      (by linarith : 2*Δ-2 ≤ 0)).trans ?_
    rw [he, Real.mul_rpow (by positivity) hu.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_ge hu hu' (by linarith : -1 ≤ 2*Δ-2)).trans_eq
      (Real.rpow_neg_one _)
  rw [strength, abs_div, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 2*h) _),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hp (abs_nonneg _)

omit [DecidableEq C] in
/-- A compact set of separated positions has one spacing and one size. -/
theorem compact_apart {A : Set (C ⊕ S → Point 2)} (hA : IsCompact A)
    (hi : ∀ x ∈ A, Injective x) : ∃ a R : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 ≤ R ∧
      ∀ x ∈ A, Apart (32*a) x ∧ ∀ k, radius (x k) ≤ R := by
  let e := (Fintype.equivFin (C ⊕ S)).symm
  have hc : Continuous fun (x : C ⊕ S → Point 2) (k : Fin (Fintype.card (C ⊕ S))) => x (e k) := by
    fun_prop
  obtain ⟨a, ha, ha', hs⟩ := Stress.Multiple.compact_spaced (hA.image hc) (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hi x hx).comp e.injective)
  obtain ⟨R, hR⟩ := hA.exists_bound_of_continuousOn continuousOn_id
  refine ⟨a/2, 2*|R|, half_pos ha, by linarith, by positivity, fun x hx => ⟨fun k m hkm => ?_,
    fun k => ?_⟩⟩
  · have h := hs _ ⟨x, hx, rfl⟩ (e.symm k) (e.symm m) fun h => hkm (e.symm.injective h)
    simp only [Equiv.apply_symm_apply] at h
    linarith
  · exact (radius_le_norm _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm x k).trans ((hR x hx).trans (le_abs_self R))) zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end

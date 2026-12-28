module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Mass

/-! # The cutoff common to all recentered face directions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

variable {U : ℝ} {t : Spacing} {m : ℕ}

def cutoff (m : ℕ) (t : Spacing) (q : Space n) := 1 - radialCut m (t.val • q.2)

theorem cutoff_continuous (n m : ℕ) (t : Spacing) : Continuous (cutoff (n := n) m t) :=
  continuous_const.sub ((radialCut_smooth m).continuous.comp (continuous_snd.const_smul t.val))

theorem cutoff_le (m : ℕ) (t : Spacing) (q : Space n) : |cutoff m t q| ≤ 1 := by
  have hh : cutoff m t q ∈ Set.Icc (0:ℝ) 1 := by
    simpa only [cutoff, shellCut, innerCut, ite_true] using shellCut_mem_Icc m true (t.val • q.2)
  exact (abs_of_nonneg hh.1).trans_le hh.2

theorem radial_chart (m : ℕ) (k : Fin n) (t : Spacing) (j : Fin 3) (s : Bool) (q : Space n) :
    radial m k (chart k t j s q) = cutoff m t q := by
  rw [radial, cutoff, radialCut, radialCut, offset, Geometry.radius_smul t.property.le]

theorem cutoff_integrable {F : Space n → ℝ} (hF : IntegrableOn F (window n R d))
    (m : ℕ) (t : Spacing) :
    IntegrableOn (fun q => cutoff m t q * F q) (window n R d) :=
  hF.bdd_mul (cutoff_continuous _ _ _).aestronglyMeasurable (c := 1)
    (ae_of_all _ fun q => (Real.norm_eq_abs _).trans_le (cutoff_le _ _ q))

theorem in_window (hb : Support f A R U) (hd : 0 ≤ d)
    (ht : t.val ≤ 1) (hm : 2 * shellSize m ≤ d*t.val) (k : Fin n)
    (l : Fin n → Fin 2) (b : Fin 3 × Fin 3) (Y : Config 2 (n+1))
    (hr : radial m k Y ≠ 0) (hw : tests f A k l b Y ≠ 0) :
    Y ∈ moving k t (R+d) d := by
  have hnear : radius (Y 0 - Y k.succ) ≤ t.val*d := by
    by_contra! h
    rw [mul_comm] at h
    exact hr (sub_eq_zero.mpr (radialCut_one_of_le (hm.trans h.le)).symm)
  refine ⟨?_, hnear⟩
  have hx : ‖Y k.succ - Y 0‖ ≤ d := by
    rw [norm_sub_rev]
    exact (Collision.norm_le_radius _).trans
      (hnear.trans (mul_le_of_le_one_left hd ht))
  have hy : ‖Y‖ ≤ R+d := (norm_le_norm_add_norm_sub (pin k Y) Y).trans
    (add_le_add (hb.location _ _ _ _ hw) ((pin_dist k Y).trans hx))
  refine (pi_norm_le_iff_of_nonneg (add_nonneg hb.radius_pos.le hd)).mpr fun i => ?_
  exact (norm_le_pi_norm Y i.succ).trans hy

def price (Δ B : ℝ) : ℝ :=
  (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * Real.sqrt 2) ^ (2 * Δ - 3) / 2)

theorem price_scale (Δ B : ℝ) (t : Spacing) :
    (-(3 * Δ) / (8 * Real.pi * B)) *
      ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) =
      price Δ B * (t.val^3)⁻¹ * t.val ^ (2*Δ) := by
  rw [← mul_assoc 2, Real.mul_rpow (by positivity) t.property.le,
    Real.rpow_sub t.property, show t.val ^ (3:ℝ) = t.val ^ (3:ℕ) by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast t.val 3, div_eq_mul_inv (t.val ^ (2*Δ))]
  unfold price
  ring

def gated (m : ℕ) (k : Fin n) (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) :
    Coeff n := fun l b => radial m k * tests f A k l b

theorem transfer_term (hb : Support f A R U) (hd : 0 ≤ d) (ht : t.val ≤ 1)
    (hm : 2 * shellSize m ≤ d*t.val) (k : Fin n)
    (l : Fin n → Fin 2) (b : Fin 3 × Fin 3) (j : Fin 3) (s : Bool) (i : Fin 2)
    (hi : IntegrableOn (word K Δ t f A k l b j s i) (moving k t (R+d) d)) :
    Integrable (term K t (gated m k f A) l b j s i) ∧
      IntegrableOn (fun q => cutoff m t q * word K Δ t f A k l b j s i (chart k t j s q))
        (window n (R+d) d) ∧
      (∫ q in window n (R+d) d, cutoff m t q * word K Δ t f A k l b j s i (chart k t j s q)) =
        (t.val^3)⁻¹ * (t.val^(2*Δ) * ∫ Y, term K t (gated m k f A) l b j s i Y) := by
  let E := moving k t (R+d) d
  let F := fun Y => radial m k Y * word K Δ t f A k l b j s i Y
  have hF : IntegrableOn F E :=
    hi.bdd_mul (radial_continuous m k).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun Y => (Real.norm_eq_abs _).trans_le (radial_le m k Y))
  have hg : E.indicator F = fun Y => t.val^(2*Δ) * term K t (gated m k f A) l b j s i Y := by
    funext Y
    by_cases hy : Y ∈ E
    · rw [Set.indicator_of_mem hy]
      unfold F word term gated
      simp only [Pi.mul_apply]
      ring
    · rw [Set.indicator_of_notMem hy]
      by_cases hr : radial m k Y = 0
      · simp [term, gated, hr]
      have hw : tests f A k l b Y = 0 := by
        by_contra h
        exact hy (in_window hb hd ht hm k l b Y hr h)
      simp [term, gated, hw]
  have hE := measurable_moving k t (R+d) d
  have hu := hF.integrable_indicator hE
  rw [hg] at hu
  have hq := transfer hF j s
  have he := hq.2
  rw [← integral_indicator hE, hg, integral_const_mul] at he
  refine ⟨?_, cutoff_integrable (transfer hi j s).1 m t, ?_⟩
  · simpa only [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos t.property (2*Δ)).ne']
      using hu.const_mul (t.val^(2*Δ))⁻¹
  · simpa only [F, radial_chart] using he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end

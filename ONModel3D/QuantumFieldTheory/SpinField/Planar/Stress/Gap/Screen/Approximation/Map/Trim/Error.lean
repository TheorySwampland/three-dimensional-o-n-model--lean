module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Trim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Moment

/-! # Uniform error from deleting tuples in the original annulus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter
open Construction
open Construction.Response (mesh mesh_val)

open Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {f : ℕ → Site → Site} {w : ℕ → Site → ℝ} {A d r m : ℕ}
    {C δ ε : ℝ}

open Approximation
open scoped Classical

namespace Approximation

variable {F : Site → Site} {u : Site → ℝ} {δ₀ : ℝ}

theorem omitted_square (P : Monomial r) (hp : P.Bound ν d C)
    (hrow : SmallRows ν A r P.color ((C*((A:ℝ)+1)) / Report.unit ν r) δ₀ ε)
    (hd : δ ≤ δ₀ / ((A:ℝ)+1)) (hf : Set.InjOn F (shell r : Set Site))
    (hi : ∀ x ∈ shell r, F x ∈ box (A*r)) (hu : ∀ x ∈ shell r, |u x| ≤ A)
    (hl : ∀ x ∈ shell r, ∀ y ∈ shell r, dist (F x) (F y) ≤ A * dist x y) :
    (∫ σ, |P.omitted δ F u σ|^2 ∂ν.toMeasure) ≤ ε^2 := by
  let Y := Finset.univ.filter (fun x : Fin P.degree → ↥(shell r) => ¬Spaced δ x)
  let v (x : Fin P.degree → ↥(shell r)) i := F (x i).val
  have hv : Function.Injective v := by
    intro x y h
    exact funext fun i => Subtype.ext (hf (x i).property (y i).property (congrFun h i))
  have hA : (A:ℝ) ≤ A+1 := le_add_of_nonneg_right zero_le_one
  refine hrow.image v hv Y (fun x => (∏ j, P.weight j (x j).val) * ∏ j, u (x j).val)
    (fun x _ i => hi _ (x i).property) ?_ ?_
  · intro x _
    have hW := weights_le P hp x
    have hw : |∏ j, u (x j).val| ≤ ((A:ℝ)+1)^P.degree := by
      rw [Finset.abs_prod, ← Fin.prod_const P.degree]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
        (hu _ (x i).property).trans hA
    rw [abs_mul, mul_div_right_comm, mul_pow]
    exact mul_le_mul hW hw (abs_nonneg _) ((abs_nonneg _).trans hW)
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    unfold Spaced at h
    push Not at h
    obtain ⟨i,j,hij,hij'⟩ := h
    have ha : 0 < (A:ℝ)+1 := by positivity
    have he := (hl _ (x i).property _ (x j).property).trans
      (mul_le_mul_of_nonneg_right hA dist_nonneg)
    refine ⟨i,j,hij,he.trans_lt ?_⟩
    have hb := hij'.trans_le (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
    exact (mul_lt_mul_of_pos_left hb ha).trans_eq (by field_simp)

theorem table_error (P : Poly r) (hp : P.Bound ν d C)
    (hb : ∀ i, (∫ σ, |(P.term i).omitted δ F u σ|^2 ∂ν.toMeasure) ≤ ε^2) :
    (∫ σ, |P.mapEval F u σ - P.trimMapEval δ F u σ|^2 ∂ν.toMeasure) ≤
      (((d:ℝ)+1) * C * ε)^2 := by
  let g := fun i σ => P.coeff i ^ 2 * |(P.term i).omitted δ F u σ|^2
  have hi (i) : Integrable (g i) ν.toMeasure :=
    ((((P.term i).continuous_omitted δ F u).abs.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  have hh (i) : (∫ σ, g i σ ∂ν.toMeasure) ≤ C^2 * ε^2 := by
    unfold g
    rw [integral_const_mul]
    exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp.coeff i) 2)
      (hb i) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have hj := integrable_finsetSum Finset.univ fun i _ => hi i
  have ht (σ) : |P.mapEval F u σ - P.trimMapEval δ F u σ|^2 ≤
      (P.size:ℝ) * ∑ i, g i σ := by
    rw [P.mapEval_sub_trimMapEval]
    simpa only [g, sq_abs, mul_pow, Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i => P.coeff i * (P.term i).omitted δ F u σ)
  have he := ((P.continuous_mapEval F u).sub (P.continuous_trimMapEval δ F u)).abs.pow 2
  refine (integral_mono (he.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hj.const_mul (P.size:ℝ)) ht).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hh i)) (Nat.cast_nonneg P.size)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
  have hs : (P.size:ℝ) ≤ d+1 :=
    (Nat.cast_le.mpr hp.size).trans (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2)
    (mul_nonneg (sq_nonneg C) (sq_nonneg ε))).trans_eq (by ring)

end Approximation

/-- Uniform in all smaller separation cutoffs, all admissible maps, and
all magnetic tables of the prescribed complexity. -/
theorem trimMap_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (A d : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᶠ r : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (f : Site → Site) (w : Site → ℝ), Set.InjOn f (shell r : Set Site) →
      (∀ x ∈ shell r, f x ∈ box (A*r)) → (∀ x ∈ shell r, |w x| ≤ A) →
      (∀ x ∈ shell r, ∀ y ∈ shell r, dist (f x) (f y) ≤ A * dist x y) →
      ∀ P : Poly r, P.Bound ν d C →
        (∫ σ, |P.mapEval f w σ - P.trimMapEval δ f w σ|^2 ∂ν.toMeasure) ≤ ε^2 := by
  have hA : 0 < (A:ℝ)+1 := by positivity
  have hu : 0 < ((d:ℝ)+1)*C := by positivity
  have he := div_pos hε hu
  obtain ⟨δ₀,hδ,hr⟩ := collision_bound hν hS h A d (mul_pos hC hA) he
  refine ⟨δ₀ / ((A:ℝ)+1),div_pos hδ hA,?_⟩
  filter_upwards [hr] with r hr δ _ hd f w hf hi hw hl P hp
  refine (table_error P hp (ε := ε/(((d:ℝ)+1)*C)) (fun i => ?_)).trans_eq ?_
  · exact omitted_square (A := A) (δ₀ := δ₀) _ (hp.term i) (hr _ (hp.term i).degree (P.term i).color)
      hd hf hi hw hl
  · rw [mul_div_cancel₀ _ hu.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end

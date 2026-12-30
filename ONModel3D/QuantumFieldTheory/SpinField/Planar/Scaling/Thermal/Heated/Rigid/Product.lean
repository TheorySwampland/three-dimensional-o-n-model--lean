module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Expect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Charge

/-! Read a product of separated charges against either the row or
the normalized outer word. One bound on the two merged words gives
the coefficient of the common quadratic estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Finset
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (prediction Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Heat (cosine)
open Heat.Angle (placement)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {β b h C N : ℝ} {ν : Collision.State} {S R : ℕ} {l : Observable → ℝ}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {z : I → Site} {r : I → ℕ} {p q : Charge Site} {s : J → Charge Site} {P : J → J → ℝ}

def ProductBound (C : ℝ) : Prop :=
  ∀ β ∈ Set.Icc 0 betaChi, ∀ (S R : ℕ) (l : Observable → ℝ) (N : ℝ), 0 < R → 0 ≤ N →
    Reader β S l → Bounded β l R N → ∀ (I : Type) [Fintype I] [DecidableEq I]
      (z : I → Site) (r : I → ℕ) (a : I → Charge Site), Inside S R z r →
      (∀ i, Local (a i) (r i)) →
      |l (cosine (∏ i, shifted (z i) (a i)))| ≤ N * ∏ i, C * size β (a i) (r i)

theorem product_bound : ∃ C : ℝ, 1 ≤ C ∧ ProductBound C := by
  obtain ⟨C,hC,hb⟩ := pieces_bound
  refine ⟨2*C,by linarith,?_⟩
  intro β hβ S R l N hR hN hl hB I _ _ z r a hz ha
  have hC₀ := zero_le_one.trans hC
  let F (c : I → Fin 2) (i : I) := part (a i) (c i)
  have hc (c i) : Continuous (F c i) := continuous_part _ _
  have hd (c i) : DependsOn (F c i) (box (r i) : Set Site) := (ha i).part _
  have he : ⇑(cosine (∏ i, shifted (z i) (a i))) =
      fun σ => ∑ c : I → Fin 2, sign c * ∏ i, F c i (moveSpin (z i) σ) := by
    funext σ
    rw [expand]
    rfl
  have hs := hl.sum univ sign (X := fun c σ => ∏ i, F c i (moveSpin (z i) σ)) fun c =>
    continuous_finsetProd _ fun i _ => (hc c i).comp (continuous_move _)
  rw [he,hs]
  let A := N * ∏ i, C * size β (a i) (r i)
  have hA (c : I → Fin 2) : |l (fun σ => ∏ i, F c i (moveSpin (z i) σ))| ≤ A :=
    (hb β hβ S R l N hR hN hl hB I z r (F c) hz (hc c) (hd c)).trans
      (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ =>
        mul_nonneg hC₀ (Detect.prediction_nonneg _ _)) fun i _ =>
          mul_le_mul_of_nonneg_left (prediction_part β (a i) (r i) (c i)) hC₀) hN)
  calc
    _ ≤ ∑ c : I → Fin 2, A := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sign_abs c)).trans (hA c))
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
      simp only [mul_assoc 2 C,prod_mul_distrib (f := fun _ => (2:ℝ)),prod_const,card_univ,A]
      push_cast
      ring

theorem ProductBound.apply (hc : ProductBound C) (hC : 1 ≤ C) (hν : Row β ν)
    (hR : 0 < R) (hN : 0 ≤ N) (hl : Reader β S l) (hb : Bounded β l R N)
    (hz : Inside S R z r) (a : I → Charge Site) (ha : ∀ i, Local (a i) (r i))
    (M : I → ℝ) (hM : ∀ i, size β (a i) (r i) ≤ M i) :
    |l (cosine (∏ i, shifted (z i) (a i)))| ≤ N * ∏ i, C * M i := by
  have hC₀ := zero_le_one.trans hC
  exact (hc β ⟨hν.pos.le,hν.le⟩ S R l N hR hN hl hb _ z r a hz ha).trans
    (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => mul_nonneg hC₀ (size_nonneg ..))
      fun i _ => mul_le_mul_of_nonneg_left (hM i) hC₀) hN)

/-- The same estimates can be used with either choice of the functional. -/
theorem placement_bound : ∃ L : ℝ, 1 ≤ L ∧
    ∀ (β : ℝ) (ν : Collision.State), Row β ν → ∀ (S R : ℕ) (N : ℝ), 0 < R → 0 ≤ N →
      ∀ (p q : Charge Site), 0 < readCharge ν p → Reader β S (outer ν p) →
      Bounded β (outer ν p) R N → ∀ (b h : ℝ) (J : Type) [Fintype J] (s : J → Charge Site)
        (P : J → J → ℝ), (∀ i j, 0 ≤ P i j) →
        (∀ (l : Observable → ℝ) (M : ℝ), 0 ≤ M → Reader β S l → Bounded β l R M →
          ∀ i j x, x = s i / s j ∨ x = s i * s j → Sized l q b (M * P i j) h x) →
        (∑ i, |placement (readCharge ν) p q b (s i) (s i)|)^2 ≤
          2 * outer ν p (cosine q) * (h * N * (L * ∑ i, ∑ j, P i j ^ 2)) := by
  obtain ⟨C,hC,hc⟩ := expect_bound
  refine ⟨C^2,one_le_pow₀ hC,?_⟩
  intro β ν hν S R N hR hN p q hp hl hb b h J _ s P hP hw
  have hC₀ := zero_le_one.trans hC
  have he := hw _ C hC₀ (expect_reader hν S) (hc β ν hν R hR)
  have hd := hw _ (N*C) (mul_nonneg hN hC₀) hl (hb.mono (le_mul_of_one_le_right hN hC))
  simp only [mul_assoc N C] at hd
  have hh := placement_sum (s := s) hν hp (fun i j => mul_nonneg hC₀ (hP i j)) he hd
  simpa only [mul_pow,← mul_sum] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end

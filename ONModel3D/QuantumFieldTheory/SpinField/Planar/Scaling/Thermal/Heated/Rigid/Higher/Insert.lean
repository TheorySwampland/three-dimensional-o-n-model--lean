module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Cap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Charge

/-! A signed insertion next to separated charges. Each predicted
factor is charged in its own higher moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Finset
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (gibbsAverage freeCube Row)
open NonGaussian (betaChi)
open Dose.Prediction (Clear Apart)
open Insertion (Products walls walls_bounded walls_depends average_translate)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Truncate (high Strong high_nonneg high_pow high_le_one high_wall)

variable {β : ℝ} {S R r : ℕ} {l : Observable → ℝ} {N C : ℝ}


open Heat (cosine)
open Heat.Angle (placement)
open NonGaussian.Bridge.Arm (readCharge)

theorem insertion : ∃ C : ℝ, 1 ≤ C ∧
    ∀ β ∈ Set.Icc 0 betaChi, ∀ (S R : ℕ) (l : Observable → ℝ) (N : ℝ), 0 < R → 0 ≤ N →
      Reader β S l → Strong β 128 l R N → ∀ (I : Type) [Fintype I] [DecidableEq I]
        (z : Option I → Site) (r : Option I → ℕ) (a : I → Charge Site) (H : Observable),
        Inside S R z r → (∀ i, Local (a i) (r (some i))) → Continuous H →
        DependsOn H (box (r none) : Set Site) →
        |l (fun σ => cosine (∏ i, shifted (z (some i)) (a i)) σ * H (moveSpin (z none) σ))| ≤
          N * (C * high β 128 H (r none)) * ∏ i, C * amount β (a i) (r (some i)) := by
  obtain ⟨C,hC,hb⟩ := pieces
  refine ⟨2*C,by linarith,?_⟩
  intro β hβ S R l N hR hN hl hB I _ _ z r a H hz ha hH hd
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let F (c : I → Fin 2) (o : Option I) : Observable := o.elim H fun i => part (a i) (c i)
  have hF (c o) : Continuous (F c o) := by
    cases o
    · exact hH
    exact continuous_part _ _
  have hFd (c o) : DependsOn (F c o) (box (r o) : Set Site) := by
    cases o
    · exact hd
    exact (ha _).part _
  have he : (fun σ => cosine (∏ i, shifted (z (some i)) (a i)) σ * H (moveSpin (z none) σ)) =
      fun σ => ∑ c : I → Fin 2, Rigid.sign c * ∏ o, F c o (moveSpin (z o) σ) := by
    funext σ
    rw [expand,sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [Fintype.prod_option]
    simp only [F,Option.elim,part_shifted]
    ring
  have hs := hl.sum univ Rigid.sign (X := fun c σ => ∏ o, F c o (moveSpin (z o) σ)) fun c =>
    continuous_finsetProd _ fun o _ => (hF c o).comp (continuous_move _)
  rw [he,hs]
  let A := N * ((C * high β 128 H (r none)) * ∏ i, C * amount β (a i) (r (some i)))
  have hA (c : I → Fin 2) : |l (fun σ => ∏ o, F c o (moveSpin (z o) σ))| ≤ A := by
    refine (hb β hβ S R l N 128 (by decide) hR hN hl hB _ z r (F c) hz (hF c) (hFd c)).trans
      (mul_le_mul_of_nonneg_left ?_ hN)
    rw [Fintype.prod_option]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ =>
      mul_nonneg hC₀ (high_nonneg ..)) fun i _ =>
        mul_le_mul_of_nonneg_left (high_part β (a i) _ (c i)) hC₀)
      (mul_nonneg hC₀ (high_nonneg ..))
  have hp : 0 ≤ high β 128 H (r none) := high_nonneg ..
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA fun _ => 0)
  calc
    _ ≤ ∑ c : I → Fin 2, A := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Rigid.sign_abs c)).trans (hA c))
    _ = N * (C * high β 128 H (r none)) * ∏ i, 2 * C * amount β (a i) (r (some i)) := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
      simp only [mul_assoc 2 C,prod_mul_distrib (f := fun _ => (2:ℝ)),prod_const,card_univ,A]
      push_cast
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ =>
        mul_nonneg (by positivity) (amount_nonneg _ _ _))
      refine mul_le_mul_of_nonneg_left ?_ hN
      nlinarith only [mul_nonneg hC₀ hp]

theorem angular : ∃ L : ℝ, 1 ≤ L ∧
    ∀ (β : ℝ) (ν : Collision.State), Row β ν → ∀ (S R : ℕ) (N : ℝ), 0 < R → 0 ≤ N →
      ∀ (p q : Charge Site), 0 < readCharge ν p → Reader β S (outer ν p) →
      Strong β 128 (outer ν p) R N → ∀ (b h : ℝ) (J : Type) [Fintype J] (s : J → Charge Site)
        (P : J → J → ℝ), (∀ i j, 0 ≤ P i j) →
        (∀ (l : Observable → ℝ) (M : ℝ), 0 ≤ M → Reader β S l → Strong β 128 l R M →
          ∀ i j x, x = s i / s j ∨ x = s i * s j → Sized l q b (M * P i j) h x) →
        (∑ i, |placement (readCharge ν) p q b (s i) (s i)|)^2 ≤
          2 * outer ν p (cosine q) * (h * N * (L * ∑ i, ∑ j, P i j ^ 2)) := by
  obtain ⟨C,hC,hc⟩ := expect_bound
  refine ⟨C^2,one_le_pow₀ hC,?_⟩
  intro β ν hν S R N hR hN p q hp hl hb b h J _ s P hP hw
  have hC₀ := zero_le_one.trans hC
  have he := hw _ C hC₀ (expect_reader hν S)
    (Truncate.strong_of_bounded (hc β ν hν R hR) (by decide) hC₀)
  have hd := hw _ (N*C) (mul_nonneg hN hC₀) hl fun X hX hs =>
    (hb X hX hs).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN hC) (high_nonneg ..))
  simp only [mul_assoc N C] at hd
  have hh := placement_sum (s := s) hν hp (fun i j => mul_nonneg hC₀ (hP i j)) he hd
  simpa only [mul_pow,← mul_sum] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher
end

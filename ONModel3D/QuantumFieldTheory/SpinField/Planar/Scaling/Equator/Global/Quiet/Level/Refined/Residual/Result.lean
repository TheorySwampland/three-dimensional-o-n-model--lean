module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Decay.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Preparing the scaled difference on the fixed disk is enough
to remove a local perturbation. The annular bounds lose only a
polynomial in the logarithm, uniformly over all measured pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual

open Filter MeasureTheory Real Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Mix (direction norm_direction direction_unit direction_smul)
open Corner.Mix (Admissible reading_unit reading_mono reading_nonneg reading_smul Together)
open Form (Triple Domain conditional information)
open Blend (fee)
open Clearance (beta width width_pos)
open Piece (Row Test Cover)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H} {x y z v Ω : H}
    {a b s t r q J K C B R : ℝ} {m n : ℕ} {N S T : Set ℂ} {p : ℂ}

open Section (charge)

theorem vanish (B : ℝ) (hq : 1 < q) (C : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 2*(9*(B*(1+|log s|)^3+2*expense C))*s^q ≤
      Dyadic.cost 1 ((q-1)/2) s := by
  let a := (q-1)/2
  have ha : 0 < a := by unfold a; linarith only [hq]
  have hv : Tendsto (fun s => 2*(9*(B*(1+|log s|)^3+2*expense C))*s^a)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (((Decay.poly ha (show 0 < 3 by decide) 1 (-1)).const_mul B).add
      ((Decay.power ha).const_mul (2*expense C))).const_mul (18:ℝ)
    rw [mul_zero,mul_zero,add_zero,mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with s hs hu
    rw [abs_of_nonpos (log_nonpos (le_of_lt hs) (le_of_lt hu))]
    ring
  filter_upwards [self_mem_nhdsWithin,hv.eventually_le_const zero_lt_one] with s hs hh
  change 0 < s at hs
  have he : s^q = s^a*(s^a*s) := by
    rw [← rpow_add_one hs.ne',← rpow_add hs,show a+(a+1) = q by unfold a; ring]
  rw [he,← mul_assoc,Dyadic.cost,one_mul]
  exact mul_le_of_le_one_left (by positivity) hh

variable [TopologicalSpace.SeparableSpace H]

theorem residual (w : Seamless M) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1)
    (h : ∀ C : ℝ, 0 ≤ C → Budget M Ω C)
    (hX : Prepares (M (ball 0 10)) Ω x J) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hq : 1 < q) : Decay.Residual M Ω x K q := by
  let C := 64*(J+K+1)
  have hc : 1 ≤ C := by unfold C; linarith only [hJ,hK]
  intro n R hR
  obtain ⟨D,hD,hd⟩ := whole w (h C (zero_le_one.trans hc)) n hR
  have ht := (Decay.power (zero_lt_one.trans hq)).eventually_le_const (half_pos one_pos)
  filter_upwards [self_mem_nhdsWithin,ht,hd,vanish D hq C] with s hs hu hb hl N S T f y hy he hp
  change 0 < s at hs
  have ht := rpow_pos_of_pos hs q
  let z := ((((s^q)⁻¹:ℝ):ℂ) • (x-y))
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = ((((s^q)⁻¹:ℝ):ℂ) • (x-y)) from rfl,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_le_iff₀ ht,mul_one]
    exact he
  have hm : x-y = ((s^q:ℝ):ℂ) • z := by
    unfold z
    rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
  obtain ⟨p,_,h₁⟩ := Piece.containing f hs
  obtain ⟨a,_,h₂⟩ := Piece.relation w f h₁ hs hx hΩ
  have h₃ := (Piece.relation w f h₁ hs hy hΩ).2.2
  have hi : join (join (M N) (M T)) (M S) ≤ M (ball 0 10) := by
    have he : N ∪ S ∪ T ⊆ ball (0:ℂ) 10 := f.inside.trans (ball_subset_ball (by norm_num))
    exact join_le.mpr ⟨join_le.mpr
      ⟨w.planar.isotone (fun _ h => he (.inl (.inl h))),w.planar.isotone (fun _ h => he (.inr h))⟩,
      w.planar.isotone (fun _ h => he (.inl (.inr h)))⟩
  have hh := polar a hΩ hx hy hz ht hu hm (C := 9*(D*(1+|log s|)^3+2*expense C)) (by
    intro v hv
    have hr := hv.normalized hX hp hJ hK
    exact price hv hr (w.planar.matrix _ isOpen_ball isBounded_ball) hi hc hΩ (by positivity)
      (hb _ _ _ f _ (norm_direction hv.ne) hr))
  rw [h₂,h₃,sub_sub_sub_cancel_right]
  exact hh.trans hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual

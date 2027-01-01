module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Schedule

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Decay.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common estimates for deleting a different local source at each index of a stream. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage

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

open Refined.Residual (Budget whole vanish polar price expense)
open Refined.Decay (Flip Local)
variable {X : ℕ → H}

def Exterior (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (X : ℕ → H) (C B q : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p ∈ ball (0:ℂ) 6, ∀ j, ∃ v u, ‖v‖ = 1 ∧ ‖u‖ = 1 ∧
    Flip M Ω v u ∧ Local M Ω v u p C B q s ∧
    ‖X j-v‖ ≤ s^q ∧ Prepares (M (ball 0 10)) Ω ((((s^q)⁻¹:ℝ):ℂ) • (X j-v)) C

def Error (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (X : ℕ → H) (C q : ℝ) : Prop :=
  ∀ n : ℕ, ∀ R : ℝ, 12 ≤ R → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N S T, Dyadic.Small n s R N S T →
    ∀ j v, ‖v‖ = 1 → ‖X j-v‖ ≤ s^q → Prepares (M (ball 0 10)) Ω ((((s^q)⁻¹:ℝ):ℂ) • (X j-v)) C →
      |charge M (X j) Ω N S T - charge M v Ω N S T| ≤ Dyadic.cost 1 ((q-1)/2) s

variable [TopologicalSpace.SeparableSpace H]

theorem residual (w : Seamless M) (hΩ : ‖Ω‖ = 1) (hx : ∀ j, ‖X j‖ = 1)
    (h : ∀ C : ℝ, 0 ≤ C → Refined.Residual.Budget M Ω C)
    (hX : ∀ j, Prepares (M (ball 0 10)) Ω (X j) J) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hq : 1 < q) : Error M Ω X K q := by
  let C := 64*(J+K+1)
  have hc : 1 ≤ C := by unfold C; linarith only [hJ,hK]
  intro n R hR
  obtain ⟨D,hD,hd⟩ := Refined.Residual.whole w (h C (zero_le_one.trans hc)) n hR
  have ht := (Decay.power (zero_lt_one.trans hq)).eventually_le_const (half_pos one_pos)
  filter_upwards [self_mem_nhdsWithin,ht,hd,vanish D hq C] with s hs hu hb hl N S T f j y hy he hp
  let x := X j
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
  obtain ⟨a,_,h₂⟩ := Piece.relation w f h₁ hs (hx j) hΩ
  have h₃ := (Piece.relation w f h₁ hs hy hΩ).2.2
  have hi : join (join (M N) (M T)) (M S) ≤ M (ball 0 10) := by
    have he : N ∪ S ∪ T ⊆ ball (0:ℂ) 10 := f.inside.trans (ball_subset_ball (by norm_num))
    exact join_le.mpr ⟨join_le.mpr
      ⟨w.planar.isotone (fun _ h => he (.inl (.inl h))),w.planar.isotone (fun _ h => he (.inr h))⟩,
      w.planar.isotone (fun _ h => he (.inl (.inr h)))⟩
  have hh := Refined.Residual.polar a hΩ (hx j) hy hz ht hu hm (C := 9*(D*(1+|log s|)^3+2*expense C)) (by
    intro v hv
    have hr := hv.normalized (hX j) hp hJ hK
    exact Refined.Residual.price hv hr (w.planar.matrix _ isOpen_ball isBounded_ball) hi hc hΩ (by positivity)
      (hb _ _ _ f _ (norm_direction hv.ne) hr))
  rw [h₂,h₃,sub_sub_sub_cancel_right]
  exact hh.trans hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The joint charge of the ring, exceptional words and previous alarms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Mirror

open Finset Real

/-- The scalar estimates used at every step of one array of tests. -/
structure Budget (K : ℕ) (b d g A C ζ : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  threshold : ∀ θ V : ℝ, θ ≤ 2*g → V ≤ C*d^(-(1/10:ℝ)) →
    d^θ + d^(1/40:ℝ) ≤ 2*(4*d^θ) - V*sqrt d
  gain : ∀ (I J : Finset Site) (W : Site → ℝ)
      (W' : Site → Fin (K^2+1) → Bool × Bool → ℝ) (θ φ f U O O' N N' Q E : ℝ),
    J ⊆ I → (I.card : ℝ) ≤ C*d^(-(1/10:ℝ)) → θ ≤ 2*g → θ+ζ ≤ φ → φ ≤ 2*g →
    0 ≤ f → 0 ≤ U →
    d^θ/3*f ≤ ((K:ℝ)*(4*d^φ) + (I.card:ℝ)*sqrt d + d^(1/40:ℝ))*f +
      (O' + N' + Q + ∑ i ∈ I, ∑ j, ∑ e, W' i j e) +
      2 * (E + O + N + ∑ i ∈ J, W i) →
    E ≤ d^A → N ≤ d^A → N' ≤ d^A → Q ≤ d^A →
    O ≤ C*d^(1/10:ℝ)*f + C*d^(20*g)*U^2 →
    O' ≤ C*d^(1/10:ℝ)*f + C*d^(20*g)*U^2 →
    (∀ i ∈ J, W i ≤ C*d^(1/6:ℝ)*U^2) →
    (∀ i ∈ I, ∀ j e, W' i j e ≤ C*d^(1/5:ℝ)*f + C*d^(20*g)*Wall.decay b i*U^2) →
    sqrt f ≤ d^(6*g)*U + d^(A/3)

variable {b g A C ζ : ℝ}

/-- A single power separation of the two adjacent thresholds works
for all scales and all candidate alarms of the stage. -/
theorem budget (K : ℕ) (hb : 3 < b) (hg : 0 < g) (hg' : g ≤ 1/300)
    (hA : 6 ≤ A) (hC : 0 ≤ C) (hζ : 0 < ζ) (hζ' : ζ ≤ g) :
    ∃ δ > (0:ℝ), ∀ d : ℝ, 0 < d → d ≤ δ → Budget K b d g A C ζ := by
  obtain ⟨Z,hZ,hdecay⟩ := Wall.decay_sum hb
  let L := ((K:ℝ)^2+1)*4
  let D := 4*(K:ℝ)+2+3*C+L*(C^2+C*Z)+2*C^2+6
  have hZ₀ := zero_le_one.trans hZ
  have hL : 0 ≤ L := by unfold L; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨δ,hδ,hδ',hm⟩ := mirror_gain hg (by linarith only [hg']) hA hD hζ hζ'
  obtain ⟨ε,hε,_,hc⟩ := absorb_power C (1/40) (-(1/10)+1/2) (by norm_num)
  refine ⟨min δ ε,lt_min hδ hε,fun d hd hd' => ?_⟩
  obtain ⟨hdδ,hdε⟩ := le_min_iff.mp hd'
  have hd₁ := hdδ.trans hδ'
  have hv (V : ℝ) (hV : V ≤ C*d^(-(1/10:ℝ))) : V*sqrt d ≤ d^(1/40:ℝ) := by
    rw [sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hd.le _)).trans ?_
    rw [mul_assoc,← Real.rpow_add hd]
    exact hc _ hd hdε
  have ht (θ : ℝ) (hθ : θ ≤ 2*g) : d^(1/40:ℝ) ≤ d^θ :=
    Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hg',hθ])
  refine ⟨hd,hd₁,fun θ V hθ hV => ?_,?_⟩
  · linarith only [hv V hV,ht θ hθ,Real.rpow_nonneg hd.le θ]

  intro I J W W' θ φ f U O O' N N' Q E hJ hV hθ hφ hφ' hf hU h hE hN hN' hQ hO hO' hW hW'
  refine hm _ hd hdδ θ φ U f hθ hφ hU hf ?_
  let B := d^φ*f + d^(20*g)*U^2 + d^(A-1)
  have hX₀ : 0 ≤ d^φ*f := by positivity
  have hY₀ : 0 ≤ d^(20*g)*U^2 := by positivity
  have hZ' : 0 ≤ d^(A-1) := by positivity
  have hX : d^φ*f ≤ B := by unfold B; linarith only [hY₀,hZ']
  have hY : d^(20*g)*U^2 ≤ B := by unfold B; linarith only [hX₀,hZ']
  have hE' : d^A ≤ B :=
    (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (show A-1 ≤ A by linarith)).trans
      (le_add_of_nonneg_left (add_nonneg hX₀ hY₀))
  have h₁ : ((K:ℝ)*(4*d^φ) + (I.card:ℝ)*sqrt d + d^(1/40:ℝ))*f ≤ (4*(K:ℝ)+2)*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hX (by positivity))
    rw [← mul_assoc (4*(K:ℝ)+2)]
    refine mul_le_mul_of_nonneg_right ?_ hf
    linarith only [hv _ hV,ht φ hφ']
  have h₂ := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (show φ ≤ 1/10 by linarith only [hφ',hg'])) hf
  have h₃ : C*d^(1/10:ℝ)*f + C*d^(20*g)*U^2 ≤ C*B := by
    rw [mul_assoc,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((add_le_add h₂ le_rfl).trans (le_add_of_nonneg_right hZ')) hC
  have hw := Wall.fault_total hd hd₁ hg' hC ((Nat.cast_le.mpr (card_le_card hJ)).trans hV) hW
  have hw' := Wall.alarm_total hd hC hf hV (hdecay I) hW'
  have h₄ : ∑ i ∈ J, W i ≤ C^2*B :=
    hw.trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hY (sq_nonneg _)))
  have h₅ : ∑ i ∈ I, ∑ j, ∑ e, W' i j e ≤ L*(C^2+C*Z)*B := by
    rw [mul_assoc L,add_mul]
    refine hw'.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₂.trans hX) (sq_nonneg _)
    · rw [mul_assoc (C*Z)]
      exact mul_le_mul_of_nonneg_left hY (by positivity)
  refine h.trans ((add_le_add (add_le_add h₁ (add_le_add (add_le_add (add_le_add (hO'.trans h₃)
    (hN'.trans hE')) (hQ.trans hE')) h₅)) (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (hE.trans hE') (hO.trans h₃)) (hN.trans hE')) h₄)
      zero_le_two)).trans_eq ?_)
  unfold D B
  ring

end Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

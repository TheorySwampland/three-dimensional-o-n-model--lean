module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Chart
import ONModel3D.StatisticalMechanics.LayerChain.Pair
import Mathlib.MeasureTheory.Integral.Prod

/-! The magnetization in a field on a quotient which contains a dyadic cube
is bounded by the one of the dyadic torus in the doubled field, up to a
surface term. The pressure increase is estimated from both sides by Jensen's
inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_mono mean_const_mul mean_add mean_const mean_neg)
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)

theorem exp_mean_le {I : Type*} [Fintype I] {N : ℕ+} {H A : (I → Spin N) → ℝ}
    (hH : Continuous H) (hA : Continuous A) :
    Real.exp (mean H A) ≤ mean H (fun σ => Real.exp (A σ)) := by
  let m := mean H A
  have h1 : mean H (fun σ => Real.exp m * (A σ + (1 - m))) ≤ mean H (fun σ => Real.exp (A σ)) := by
    refine mean_mono hH (continuous_const.mul (hA.add continuous_const)) hA.rexp fun σ => ?_
    have h2 := Real.add_one_le_exp (A σ - m)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos m).le
    rw [← Real.exp_add, add_sub_cancel] at h3
    linarith
  rw [mean_const_mul, mean_add H hA continuous_const hH, mean_const hH] at h1
  have h4 : mean H A + (1 - m) = 1 := by simp only [m]; ring
  rwa [h4, mul_one] at h1

section Split

theorem integral_double_mono {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F G : X → Y → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hle : ∀ x y, F x y ≤ G x y) :
    (∫ x, ∫ y, F x y ∂ν ∂μ) ≤ ∫ x, ∫ y, G x y ∂ν ∂μ := by
  have h1 : Integrable (Function.uncurry F) (μ.prod ν) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (Function.uncurry G) (μ.prod ν) :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h3 (x : X) : Integrable (F x) ν :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h4 (x : X) : Integrable (G x) ν :=
    (hG.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  exact integral_mono h1.integral_prod_left h2.integral_prod_left fun x =>
    integral_mono (h3 x) (h4 x) (hle x)

variable {N : ℕ+} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

/-- An exponent which is a sum of two parts up to a bounded error. -/
theorem integral_split_le (d : I ⊕ J ≃ T) {S : (T → Spin N) → ℝ} {U : (I → Spin N) → ℝ}
    {W : (J → Spin N) → ℝ} (hS : Continuous S) (hU : Continuous U) (hW : Continuous W) {B : ℝ}
    (h : ∀ η ζ, |S (joinSpins N d (η, ζ)) - (U η + W ζ)| ≤ B) :
    (∫ σ, Real.exp (S σ) ∂spinProduct N T) ≤ Real.exp B *
      ((∫ η, Real.exp (U η) ∂spinProduct N I) * ∫ ζ, Real.exp (W ζ) ∂spinProduct N J) ∧
    Real.exp (-B) *
      ((∫ η, Real.exp (U η) ∂spinProduct N I) * ∫ ζ, Real.exp (W ζ) ∂spinProduct N J) ≤
        ∫ σ, Real.exp (S σ) ∂spinProduct N T := by
  have hint (c : ℝ) : (∫ ζ, ∫ η, Real.exp (c + (U η + W ζ)) ∂spinProduct N I ∂spinProduct N J) =
      Real.exp c * ((∫ η, Real.exp (U η) ∂spinProduct N I) *
        ∫ ζ, Real.exp (W ζ) ∂spinProduct N J) := by
    simp only [Real.exp_add, integral_const_mul, integral_mul_const]
  have hc (c : ℝ) : Continuous (Function.uncurry fun (ζ : J → Spin N) (η : I → Spin N) =>
      Real.exp (c + (U η + W ζ))) :=
    (continuous_const.add ((hU.comp continuous_snd).add (hW.comp continuous_fst))).rexp
  have hj : Continuous (Function.uncurry fun (ζ : J → Spin N) (η : I → Spin N) =>
      Real.exp (S (joinSpins N d (η, ζ)))) :=
    (hS.comp ((LayerChain.continuous_joinSpins d).comp
      (continuous_snd.prodMk continuous_fst))).rexp
  rw [integral_joinSpins d (hS.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ← hint, ← hint]
  constructor
  · refine integral_double_mono _ _ hj (hc B) fun ζ η => Real.exp_le_exp.mpr ?_
    linarith [(abs_le.mp (h η ζ)).2]
  · refine integral_double_mono _ _ (hc (-B)) hj fun ζ η => Real.exp_le_exp.mpr ?_
    linarith [(abs_le.mp (h η ζ)).1]

end Split

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {β : ℝ}
  (p : Site →+ T) (k : ℕ) (e : Fin N)

/-- The sites of the cube and the remaining sites. -/
def splitChart (hi : Function.Injective (chart p k)) :
    DyadicTorus k ⊕ {t : T // t ∉ Set.range (chart p k)} ≃ T :=
  ((Equiv.ofInjective _ hi).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range (chart p k)))

omit [DecidableEq T] in
theorem partition_tilt_pos (h : ℝ) : 0 < partition (tilt β p e h) :=
  LeeYang.partition_pos (continuous_tilt β p e h)

/-- The total spin of the cube. -/
def cubeTotal (σ : T → Spin N) : ℝ := total e fun x => σ (chart p k x)

omit [Fintype T] [DecidableEq T] in
theorem continuous_cubeTotal : Continuous (cubeTotal p k e) :=
  (continuous_total e _).comp (continuous_pi fun _ => continuous_apply _)

omit [DecidableEq T] in
theorem mean_cubeTotal (h : ℝ) : mean (tilt β p e h) (cubeTotal p k e) =
    Fintype.card (DyadicTorus k) * level β p e h := by
  unfold cubeTotal total
  rw [mean_finset_sum β p e h _ fun x => continuous_spin_coord (chart p k x) e]
  simp [mean_level]

/-- A spin along the field. -/
def upright : Spin N := ⟨PhaseDiagram.Length.pole e, by simp [PhaseDiagram.Length.pole]⟩

/-- The part of the exponent read outside the cube. -/
def remainder (β h : ℝ) (hi : Function.Injective (chart p k))
    (ζ : {t : T // t ∉ Set.range (chart p k)} → Spin N) : ℝ :=
  β * outer p k (joinSpins N (splitChart p k hi) (fun _ => upright e, ζ)) + h * ∑ t, (ζ t).val e

theorem continuous_outer : Continuous (outer (N := N) p k) := by
  refine continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact (continuous_subtypeVal.comp (continuous_apply t)).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply _))
  · exact continuous_const

omit [Fintype T] in
theorem join_chart (hi : Function.Injective (chart p k)) (η : DyadicTorus k → Spin N)
    (ζ : {t : T // t ∉ Set.range (chart p k)} → Spin N) (x : DyadicTorus k) :
    joinSpins N (splitChart p k hi) (η, ζ) (chart p k x) = η x :=
  joinSpins_left (splitChart p k hi) η ζ x

/-- The exponent splits up to a surface term. -/
theorem exponent_split (hβ : 0 ≤ β) (hi : Function.Injective (chart p k)) (h s : ℝ)
    (η : DyadicTorus k → Spin N) (ζ : {t : T // t ∉ Set.range (chart p k)} → Spin N) :
    let σ := joinSpins N (splitChart p k hi) (η, ζ)
    |tilt β p e h σ + (s - h) * cubeTotal p k e σ -
      (tilt β (dyadicProjection k) e s η + remainder p k e β h hi ζ)| ≤
        β * (9 * ((2:ℝ)^(k+2))^2) := by
  intro σ
  have h1 := energy_chart p k hi σ
  have h2 : (fun x => σ (chart p k x)) = η := funext (join_chart p k hi η ζ)
  have h3 : outer p k σ =
      outer p k (joinSpins N (splitChart p k hi) (fun _ => upright e, ζ)) := by
    refine outer_congr fun t ht => ?_
    exact (joinSpins_right (splitChart p k hi) η ζ ⟨t, ht⟩).trans
      (joinSpins_right (splitChart p k hi) (fun _ => upright e) ζ ⟨t, ht⟩).symm
  have h4 : total e σ = total e η + ∑ t, (ζ t).val e := by
    rw [total, ← (splitChart p k hi).sum_comp, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_)
      (Finset.sum_congr rfl fun t _ => ?_)
    · exact congrArg (fun r : Spin N => r.val e) (joinSpins_left (splitChart p k hi) η ζ x)
    · exact congrArg (fun r : Spin N => r.val e) (joinSpins_right (splitChart p k hi) η ζ t)
  have h5 : cubeTotal p k e σ = total e η := by rw [cubeTotal, h2]
  rw [h2, h3] at h1
  have h6 : tilt β p e h σ + (s - h) * cubeTotal p k e σ -
      (tilt β (dyadicProjection k) e s η + remainder p k e β h hi ζ) =
        β * (torusEnergy p σ - (torusEnergy (dyadicProjection k) η +
          outer p k (joinSpins N (splitChart p k hi) (fun _ => upright e, ζ)))) := by
    rw [tilt, tilt, h4, h5, remainder, action, action]
    ring
  rw [h6, abs_mul, abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left h1 hβ

theorem level_transfer (hβ : 0 ≤ β) (hi : Function.Injective (chart p k)) {h : ℝ} (hh : 0 < h) :
    level β p e h ≤ level β (dyadicProjection k) e (2 * h) + 18 * β / (h * 2^(k+2)) := by
  let s : ℝ := 2^(k+2)
  have hs : 0 < s := by positivity
  let B := β * (9 * s^2)
  let V : ℝ := Fintype.card (DyadicTorus k)
  have hV : V = s^3 := by
    simp only [V, s]
    rw [show Fintype.card (DyadicTorus k) = (2^(k+2))^3 by simp [DyadicTorus]]
    push_cast
    rfl
  let Z (t : ℝ) := partition (tilt β (dyadicProjection k) e t)
  have hZ (t : ℝ) : 0 < Z t := partition_tilt_pos _ e t
  let P (t : ℝ) := ∫ σ, Real.exp (tilt β p e h σ + (t - h) * cubeTotal p k e σ) ∂spinProduct N T
  have hP (t : ℝ) : Continuous fun σ => tilt β p e h σ + (t - h) * cubeTotal p k e σ :=
    (continuous_tilt β p e h).add ((continuous_cubeTotal p k e).const_mul _)
  let W := remainder p k e β h hi
  have hW : Continuous W :=
    (((continuous_outer p k).comp ((LayerChain.continuous_joinSpins (splitChart p k hi)).comp
      (continuous_const.prodMk continuous_id))).const_mul β).add
        ((continuous_finsetSum _ fun t _ => continuous_spin_coord t e).const_mul h)
  let Q := ∫ ζ, Real.exp (W ζ) ∂spinProduct N {t : T // t ∉ Set.range (chart p k)}
  have hQ : 0 < Q :=
    integral_exp_pos (hW.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hbd (t : ℝ) : P t ≤ Real.exp B * (Z t * Q) ∧ Real.exp (-B) * (Z t * Q) ≤ P t :=
    integral_split_le (splitChart p k hi) (hP t) (continuous_tilt β _ e t) hW
      fun η ζ => exponent_split p k e hβ hi h t η ζ
  have hup := (hbd (2*h)).1
  have hdown := (hbd h).2
  have hPh : P h = partition (tilt β p e h) := by
    simp only [P, sub_self, zero_mul, add_zero]
    rfl
  have j1 : Real.exp (h * (V * level β p e h)) ≤ P (2*h) / P h := by
    have := exp_mean_le (continuous_tilt β p e h) ((continuous_cubeTotal p k e).const_mul h)
    rw [mean_const_mul, mean_cubeTotal] at this
    refine this.trans_eq ?_
    rw [hPh, mean]
    congr 1
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [← Real.exp_add]
    ring_nf
  have j2 : Real.exp (-(h * (V * level β (dyadicProjection k) e (2*h)))) ≤ Z h / Z (2*h) := by
    have := exp_mean_le (continuous_tilt β (dyadicProjection k) e (2*h))
      ((continuous_total e (DyadicTorus k)).const_mul (-h))
    rw [mean_const_mul, mean_total, neg_mul] at this
    refine this.trans_eq ?_
    rw [mean]
    congr 1
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [← Real.exp_add, tilt]
    ring_nf
  have hP0 : 0 < P h := by rw [hPh]; exact partition_tilt_pos p e h
  have h7 : Real.exp (h * (V * level β p e h)) *
      Real.exp (-(h * (V * level β (dyadicProjection k) e (2*h)))) ≤ Real.exp (2 * B) := by
    refine (mul_le_mul j1 j2 (Real.exp_pos _).le (by positivity)).trans ?_
    have h8 : P (2*h) * Z h ≤ Real.exp (2*B) * (P h * Z (2*h)) := by
      have e1 : Real.exp (2*B) * Real.exp (-B) = Real.exp B := by
        rw [← Real.exp_add]
        ring_nf
      calc
        P (2*h) * Z h ≤ Real.exp B * (Z (2*h) * Q) * Z h :=
          mul_le_mul_of_nonneg_right hup (hZ h).le
        _ = Real.exp (2*B) * (Real.exp (-B) * (Z h * Q)) * Z (2*h) := by
          rw [← e1]
          ring
        _ ≤ Real.exp (2*B) * P h * Z (2*h) := by
          have := hZ (2*h)
          gcongr
        _ = _ := by ring
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hP0 (hZ _))]
    exact h8
  rw [← Real.exp_add, Real.exp_le_exp] at h7
  have hVp : 0 < h * V := mul_pos hh (by rw [hV]; positivity)
  refine le_of_mul_le_mul_left ?_ hVp
  have h9 : h * V * (18 * β / (h * s)) = 2 * B := by
    simp only [B]
    rw [hV]
    field_simp
    ring
  change h * V * level β p e h ≤ h * V * (level β (dyadicProjection k) e (2*h) +
    18 * β / (h * s))
  rw [mul_add, h9]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end

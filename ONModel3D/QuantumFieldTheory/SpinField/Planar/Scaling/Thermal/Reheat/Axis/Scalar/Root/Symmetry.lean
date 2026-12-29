module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Pair
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Monomial
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation
import Mathlib.Tactic.Ring

/-! Sign changes, the trace identity, and exchange of magnetic readings
pass to separated sample limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open FixedCenter.Large.Charge.Pairing (flip flip_apply)
open Stress (position)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private theorem continuous_word {n : ℕ} (l : Fin n → Fin 2) (w : Fin n → Site) :
    Continuous (fun σ : Ω => ∏ p, (σ (w p)).val (l p)) :=
  continuous_finsetProd _ fun p _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) (l p)).continuous.comp (continuous_spin 2 (w p))

private theorem entry_signs (b : Length.Band) (z : Spacing) {W : Ω → ℝ}
    {T : Finset Site} (hW : Contact.ScalarTest T W)
    {n : ℕ} (l : Fin n → Fin 2) (w : Fin n → Site) (k : Fin 2) :
    (∏ p, if l p = k then (-1:ℝ) else 1) * entry b z W l w = entry b z W l w := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := flip k
  let μ := XY.freeState b
  let f (σ : Ω) := W σ * ∏ p, (σ (w p)).val (l p)
  let s := ∏ p, if l p = k then (-1:ℝ) else 1
  have hf : Continuous f := hW.continuous.mul (continuous_word l w)
  have hIso := XY.freeState_isotropic (Length.in_band b.property).1.le
  have hi : (∫ σ, f (rotateConfig U σ) ∂μ.toMeasure) = ∫ σ, f σ ∂μ.toMeasure := by
    rw [← integral_map (rotateConfig U).measurable.aemeasurable hf.aestronglyMeasurable]
    change (∫ σ, f σ ∂(rotateLaw U μ).toMeasure) = _
    rw [show rotateLaw U μ = μ from hIso U]
  have hflip (σ : Ω) (p : Fin n) : ((rotateConfig U σ) (w p)).val (l p) =
      (if l p = k then (-1:ℝ) else 1) * (σ (w p)).val (l p) := by
    refine (flip_apply (N := 2) k (l p) (σ (w p)).val).trans ?_
    by_cases hk : l p = k
    · calc
        _ = -(σ (w p)).val (l p) := ite_eq_left (show (l p : Fin (2 : ℕ+)) = k from hk)
        _ = _ := by rw [ite_eq_left hk,neg_one_mul]
    · calc
        _ = (σ (w p)).val (l p) := ite_eq_right (show (l p : Fin (2 : ℕ+)) ≠ k from hk)
        _ = _ := by rw [ite_eq_right hk,one_mul]
  have he (σ : Ω) : f (rotateConfig U σ) = s * f σ := by
    unfold f s
    rw [hW.invariant U σ]
    simp only [hflip,Finset.prod_mul_distrib]
    ring
  simp_rw [he,integral_const_mul] at hi
  change s * (z.val^n * ∫ σ, f σ ∂μ.toMeasure) = z.val^n * ∫ σ, f σ ∂μ.toMeasure
  rw [mul_left_comm,hi]

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing} {X : ℕ → Table} {F : Entries} {D : ℝ}

theorem Samples.signs (h : Samples b a z X F D) (ha : Vanishing a)
    {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2)
    (hi : Function.Injective (Fin.cons x y)) (k : Fin 2) (i j : Fin 3) :
    (∏ p, if l p = k then (-1:ℝ) else 1) * F n l y i j x = F n l y i j x := by
  let w := fun q => Collision.cell (a q) ∘ relative y x
  have hw : Tendsto (fun q => position (a q) ∘ w q) atTop (𝓝 (relative y x)) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  have ht := Reads.limit h.reads l hi i j hw
  refine tendsto_nhds_unique_of_eventuallyEq ((tendsto_const_nhds (x := ∏ p,
    if l p = k then (-1:ℝ) else 1)).mul ht) ht ?_
  filter_upwards [h.tests] with q hq
  exact entry_signs (b q) (z q) (hq i j) l (w q) k

theorem Samples.traceless (h : Samples b a z X F D) (ha : Vanishing a)
    {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2)
    (hi : Function.Injective (Fin.cons x y)) : ∑ i, F n l y i i x = 0 := by
  let w := fun q => Collision.cell (a q) ∘ relative y x
  have hw : Tendsto (fun q => position (a q) ∘ w q) atTop (𝓝 (relative y x)) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  have ht := tendsto_finsetSum Finset.univ (fun i _ => Reads.limit h.reads l hi i i hw)
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [h.trace,h.tests] with q hq htq
  let G (σ : Ω) := ∏ p, (σ (w q p)).val (l p)
  have hG : Continuous G := continuous_word l (w q)
  have hG' (i : Fin 3) :
      Integrable (fun σ => X q i i σ * G σ) (XY.freeState (b q)).toMeasure :=
    ((htq i i).continuous.mul hG).integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∑ i, (z q).val^n * ∫ σ, X q i i σ * G σ ∂(XY.freeState (b q)).toMeasure) = 0
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hG' i)]
  simp only [← Finset.sum_mul,hq,zero_mul,integral_zero,mul_zero]

theorem Reads.swap (h : Reads b a z X F) (ha : Vanishing a) (r : ℝ) (hr : 0 < r) :
    PairSwap F r := by
  apply Curl.pair_swap _ r hr
  intro u v x huv hx hv i j
  have hsep {p q : Point 2} (hpq : p ≠ q) (hp : x ≠ p) (hq : x ≠ q) :
      Function.Injective (Fin.cons x (![p,q] : Config 2 2)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,Matrix.injective_pair_iff_ne.mpr hpq⟩
    rintro ⟨k,hk⟩
    fin_cases k
    · exact hp hk.symm
    · exact hq hk.symm
  let w := fun k => Collision.cell (a k) ∘ relative ![u,v] x
  let w' := fun k => Collision.cell (a k) ∘ relative ![v,u] x
  have hw : Tendsto (fun k => position (a k) ∘ w k) atTop (𝓝 (relative ![u,v] x)) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  have hw' : Tendsto (fun k => position (a k) ∘ w' k) atTop (𝓝 (relative ![v,u] x)) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (h.limit (fun _ => 0) (hsep huv hx hv) i j hw)
    (h.limit (fun _ => 0) (hsep huv.symm hv hx) i j hw') (Eventually.of_forall fun k => ?_)
  have h₀ : w k 0 = w' k 1 := rfl
  have h₁ : w k 1 = w' k 0 := rfl
  simp only [entry,Fin.prod_univ_two,h₀,h₁]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun σ => congrArg (X k i j σ * ·) (mul_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root
end

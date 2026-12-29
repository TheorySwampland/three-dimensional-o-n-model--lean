module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Place
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Mixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Map
import Mathlib.Tactic.Ring

/-! Ordinary local density gives one finite magnetic polynomial whose
square loss stays small on the moving rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Infrared.Moving (sample word unitLaw scaledMesh scaledUnit)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear
open Stress.Shear.Net.Window (Atom raw placed placed_total)
open Stress.Shear.Net.Packet (inclusion inclusion_dense)
open Planar.Recovery.Layer.Match.Sphere (Row unit)
open Uniqueness.Rank.Radial.Wall (RealizesRow)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Q : FieldLaw 2}

private theorem word_pair_limit (h : Realization S b a z Q) (hS : IsRawField S)
    (hr : FirstZero.RegularLaw (unitLaw Q)) (A B : Block) :
    Tendsto (fun k => Infrared.pairing (XY.freeState (b k)) (sample hS (a k) (z k) (word A))
      (sample hS (a k) (z k) (word B))) atTop
      (𝓝 ⟪raw hr.products A,raw hr.products B⟫_ℝ) := by
  let f := Fin.append A.tests B.tests
  change Tendsto _ atTop
    (𝓝 ⟪Net.Law.product hr.products A.tests,Net.Law.product hr.products B.tests⟫_ℝ)
  rw [Net.Law.inner_product]
  have ht := ((fieldRow_limit h).2 _ f).2.2
  refine ht.congr fun k => ?_
  have hc : Continuous (fun ω : Field 2 => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  rw [mixedMoment,integral_fieldRow hS (b k) (a k) (z k) hc]
  apply integral_congr_ae
  exact ae_of_all _ fun σ => by
    simp only [f,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
    rfl

private theorem mixed_word (h : Realization S b a z Q) (hS : IsRawField S)
    (hr : FirstZero.RegularLaw (unitLaw Q)) (p : Expansion)
    {u : Net.Space (unitLaw Q)} (hu : RealizesRow (row p) u) (A : Block) :
    Tendsto (fun k => Infrared.pairing (XY.freeState (b k)) (evaluate hS (a k) (z k) p)
      (sample hS (a k) (z k) (word A))) atTop (𝓝 ⟪u,raw hr.products A⟫_ℝ) := by
  have ha (a' : Spacing) : scaledMesh unit a' = a' := Subtype.ext (div_one _)
  have hz (z' : Spacing) : scaledUnit 0 unit z' = z' := Subtype.ext (by simp [scaledUnit])
  simpa only [ha,hz,Infrared.pairing] using mixed_word_scaled h hS hr p 0 unit
    (by simpa only [Row.shrink_unit] using hu) A

private theorem pairing_comm (ν : Collision.State) (X Y : Infrared.Observable) :
    Infrared.pairing ν X Y = Infrared.pairing ν Y X :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

private theorem pairing_linear {ι : Type} (ν : Collision.State) (X : Infrared.Observable)
    (Y : ι → Infrared.Observable) (c : ι →₀ ℝ) :
    Infrared.pairing ν X (Finsupp.linearCombination ℝ Y c) =
      ∑ j ∈ c.support, c j * Infrared.pairing ν X (Y j) := by
  have hi (j : ι) : Integrable (fun σ => c j * (X σ * Y j σ)) ν.toMeasure :=
    (Infrared.integrable_mul ν X (Y j)).const_mul _
  simp only [Infrared.pairing,Finsupp.linearCombination_apply,Finsupp.sum,
    ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm (X _)]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [integral_const_mul]

private theorem linear_limit {ι : Type} {μ : FieldLaw 2}
    {X : ℕ → Infrared.Observable} {Y : ℕ → ι → Infrared.Observable}
    {u : Net.Space μ} {v : ι → Net.Space μ}
    (h : ∀ j, Tendsto (fun k => Infrared.pairing (XY.freeState (b k)) (X k) (Y k j))
      atTop (𝓝 ⟪u,v j⟫_ℝ)) (c : ι →₀ ℝ) :
    Tendsto (fun k => Infrared.pairing (XY.freeState (b k)) (X k)
      (Finsupp.linearCombination ℝ (Y k) c)) atTop
      (𝓝 ⟪u,Finsupp.linearCombination ℝ v c⟫_ℝ) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,real_inner_smul_right]
  exact (tendsto_finsetSum c.support fun j _ => (h j).const_mul (c j)).congr
    fun k => (pairing_linear (XY.freeState (b k)) (X k) (Y k) c).symm

private theorem loss_eq (ν : Collision.State) (X Y : Infrared.Observable) :
    (∫ σ, (X σ - Y σ)^2 ∂ν.toMeasure) =
      Infrared.pairing ν X X + Infrared.pairing ν Y Y - 2 * Infrared.pairing ν X Y := by
  have ix := Infrared.integrable_mul ν X X
  have iy := Infrared.integrable_mul ν Y Y
  have ixy := (Infrared.integrable_mul ν X Y).const_mul 2
  calc
    _ = ∫ σ, X σ * X σ + Y σ * Y σ - 2 * (X σ * Y σ) ∂ν.toMeasure :=
      integral_congr_ae (ae_of_all _ fun _ => by dsimp only; ring)
    _ = _ := by
      erw [integral_sub (ix.add iy) ixy,integral_add ix iy,integral_const_mul]
      rfl

theorem polynomial_approx (h : Realization S b a z Q) (hS : IsRawField S)
    (hr : FirstZero.RegularLaw (unitLaw Q))
    (hk : RepresentsCompactMoments (unitLaw Q) (Reheat.componentKernel Q)) (p : Expansion)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Atom →₀ ℝ, ∀ᶠ k in atTop,
      (∫ σ, (evaluate hS (a k) (z k) p σ -
        Finsupp.linearCombination ℝ (fun A : Atom =>
          sample hS (a k) (z k) (word (A.val.place 3 ⟨16,by norm_num⟩ 0))) q σ)^2
        ∂(XY.freeState (b k)).toMeasure) ≤ ε := by
  obtain ⟨u,hu,hu₂,_⟩ := realize h hS hr p
  let d : Spacing := ⟨16,by norm_num⟩
  let A' (A : Atom) := A.val.place 3 d 0
  let v (A : Atom) := placed hr.products 3 0 d A
  have hd := placed_total hr hk 3 0 d
  obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp (inclusion_dense hd) u (Real.sqrt ε)
    (Real.sqrt_pos.mpr hε)
  let w := Finsupp.linearCombination ℝ v q
  have hw : ‖(u : Net.Space (unitLaw Q)) - w‖ < Real.sqrt ε := by
    rw [dist_eq_norm] at hq
    exact hq
  have hw₂ := (pow_lt_pow_left₀ hw (norm_nonneg _) (by decide : (2:ℕ) ≠ 0))
  rw [Real.sq_sqrt hε.le] at hw₂
  let X (k : ℕ) := evaluate hS (a k) (z k) p
  let Y (k : ℕ) (A : Atom) := sample hS (a k) (z k) (word (A' A))
  let P (k : ℕ) := Finsupp.linearCombination ℝ (Y k) q
  have hmix : Tendsto (fun k => Infrared.pairing (XY.freeState (b k)) (X k) (P k))
      atTop (𝓝 ⟪(u : Net.Space (unitLaw Q)),w⟫_ℝ) :=
    linear_limit (fun A => mixed_word h hS hr p hu (A' A)) q
  have hpoly (A : Atom) : Tendsto (fun k => Infrared.pairing (XY.freeState (b k)) (P k) (Y k A))
      atTop (𝓝 ⟪w,v A⟫_ℝ) := by
    rw [real_inner_comm]
    exact (linear_limit (fun B => word_pair_limit h hS hr (A' A) (A' B)) q).congr
      fun k => pairing_comm _ _ _
  have h₂ := linear_limit hpoly q
  change Tendsto (fun k => Infrared.pairing (XY.freeState (b k)) (P k) (P k))
    atTop (𝓝 ⟪w,w⟫_ℝ) at h₂
  have h₁ : Tendsto (fun k => Infrared.pairing (XY.freeState (b k)) (X k) (X k))
      atTop (𝓝 (‖(u : Net.Space (unitLaw Q))‖^2)) := by
    change Tendsto _ atTop (𝓝 (‖u‖^2))
    simpa only [Infrared.pairing,sq,X] using hu₂
  have ht := (h₁.add h₂).sub (hmix.const_mul 2)
  have he : ‖(u : Net.Space (unitLaw Q))‖^2 + ‖w‖^2 - 2 * ⟪(u : Net.Space (unitLaw Q)),w⟫_ℝ =
      ‖(u : Net.Space (unitLaw Q)) - w‖^2 := by
    rw [norm_sub_sq_real]
    ring
  rw [real_inner_self_eq_norm_sq,he] at ht
  refine ⟨q,?_⟩
  filter_upwards [ht.eventually_le_const hw₂] with k hbound
  exact (loss_eq (XY.freeState (b k)) (X k) (P k)).le.trans hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end

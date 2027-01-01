module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lift the band estimate to a joint table. Reports can be padded independently in the center. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability)
open Block (region)
open scoped Classical ProbabilityTheory

local notation "Ω" => SpinConfiguration 2

variable {W B : Type} [Fintype W] [Fintype B] {c : Site} {L n N : ℕ} {ν : ProbabilityMeasure Ω}

private theorem tableMean_report (Q : Sensor W c L) (κ : Site → Level W B) (h : box n ⊆ box N)
    (η : Word B n) (K : Word B n → Table W B N → ℝ) (σ : Ω) :
    tableMean Q κ η (fun z => K (report h z) z) σ = tableMean Q κ η (K η) σ := by
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : report h z = η
  · change _ * K (report h z) z = _
    rw [hz]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have h₀ : given Q κ η σ i.val (z ⟨i.val,h i.property⟩) = 0 := by
    unfold given
    rw [dite_eq_left i.property]
    exact ite_eq_right hi
  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨i.val,h i.property⟩ : ↥(box N))) h₀,zero_mul,zero_mul]

private theorem tableMean_sub (Q : Sensor W c L) (κ : Site → Level W B) (η : Word B n)
    (F H : Table W B N → ℝ) (x : ℝ) (σ : Ω) :
    tableMean Q κ η (fun z => F z * H z - x * H z) σ =
      tableMean Q κ η (fun z => F z * H z) σ - x * tableMean Q κ η H σ := by
  unfold tableMean
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem separation (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C a : ℝ, 0 < δ ∧ 0 < C ∧ 0 < a ∧
    ∀ {W B : Type} [Fintype W] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      {c : Site} {L m n N : ℕ} (Q : Sensor W c L) (κ : Site → Level W B) (h : box n ⊆ box N),
      m+16 ≤ n → (through Q κ).Small n (domain n \ box m) δ →
      ∀ (F : Table W B N → ℝ) (H : Word B n → Table W B N → ℝ), (∀ z, |F z| ≤ 1) →
        ReadsOn (fun i : ↥(box N) => i.val ∈ (box m : Set Site)) F → (∀ η z, |H η z| ≤ 1) →
        (∀ η, ReadsOn (fun i : ↥(box N) => ¬ i.val ∈ (domain n : Set Site)) (H η)) →
        |∑ z, joint Q κ ν z * ((F z - guess Q κ ν F (report h z)) * H (report h z) z)| ≤
          C * (1+(n:ℝ))^2 * Real.exp (-(a*((n:ℝ)-m))) := by
  obtain ⟨δ,C,a,hδ,hC,ha,hs⟩ := Exterior.screen hν
  refine ⟨δ,C,a,hδ,hC,ha,?_⟩
  intro W B _ _ _ _ c L m n N Q κ h hmn hsmall F H hF hFm hH hHo
  let P := through Q κ
  let ρ : Measure (Word B n) := finiteLaw (P.mass ν)
  have htotal : ∑ y : Word B n, P.mass ν y = 1 := by
    unfold Recovery.Letter.Sensor.mass
    rw [← integral_finsetSum _ fun y _ => (P.weight_test y).integrable _]
    have (σ : Ω) : ∑ y : Word B n, P.weight y σ = 1 := (P.array n σ).total
    simp only [this,integral_const,probReal_univ,one_smul]
  have hρ : IsProbabilityMeasure ρ :=
    finiteLaw_probability (fun y => (P.mass_pos ν y).le) htotal
  have hr : P.Records ν ρ := by
    intro y
    have he : ρ {y} = ENNReal.ofReal (P.mass ν y) := by
      simp [ρ,finiteLaw,Set.indicator]
    exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_ofReal (P.mass_pos ν y).le)
  let f (η : Word B n) := tableMean Q κ η F
  let g (η : Word B n) := tableMean Q κ η (H η)
  have hf (η : Word B n) : Test (f η) 1 :=
    ⟨tableMean_measurable Q κ η F,tableMean_abs Q κ η hF⟩
  have hg (η : Word B n) : Test (g η) 1 :=
    ⟨tableMean_measurable Q κ η (H η),tableMean_abs Q κ η (hH η)⟩
  have hmd : box m ⊆ domain n := Critical.Cut.box_subset (by omega)
  have ht := hs hr hmn hsmall f g hf (fun η σ τ he => tableMean_depends Q κ η hFm
    fun i hi x hx => he x (Block.tile_subset hi hx)) hg (fun η σ τ he => by
      refine tableMean_depends Q κ η (S := (domain n : Set Site)ᶜ) (hHo η) fun i hi x hx =>
        he x fun hx' => hi ?_
      rw [Finset.mem_coe,Block.mem_region,Block.mem_tile.mp hx] at hx'
      exact hx')
  refine le_trans (le_of_eq (congrArg abs ?_)) ht
  let K (η : Word B n) (z : Table W B N) := F z * H η z - guess Q κ ν F η * H η z
  have hK (z : Table W B N) : (F z - guess Q κ ν F (report h z)) * H (report h z) z =
      K (report h z) z := by unfold K; ring
  simp only [hK]
  rw [joint_sum Q κ h]
  have hint : Integrable (fun p : Word B n × Ω => (f p.1 p.2 - ∫ τ, f p.1 τ ∂P.posterior ν n p.1) *
      g p.1 p.2) (ρ ⊗ₘ P.posterior ν n) := by
    refine Integrable.of_bound (measurable_from_prod_countable_right fun η =>
      show Measurable fun σ => (f η σ - ∫ τ, f η τ ∂P.posterior ν n η) * g η σ from
        ((hf η).1.sub measurable_const).mul (hg η).1).aestronglyMeasurable 2 (ae_of_all _ fun p => ?_)
    have he : |∫ τ, f p.1 τ ∂P.posterior ν n p.1| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := P.posterior ν n p.1) (f := f p.1) (C := 1)
        (ae_of_all _ fun τ => (Real.norm_eq_abs _).trans_le ((hf p.1).2 τ))
      simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using this
    rw [Real.norm_eq_abs,abs_mul]
    have h₁ := (abs_sub (f p.1 p.2) (∫ τ, f p.1 τ ∂P.posterior ν n p.1)).trans
      (add_le_add ((hf p.1).2 p.2) he)
    rw [one_add_one_eq_two] at h₁
    exact (mul_le_mul h₁ ((hg p.1).2 p.2) (abs_nonneg _) zero_le_two).trans_eq (mul_one 2)
  rw [Measure.integral_compProd hint,integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [hr η,smul_eq_mul]
  refine congrArg (P.mass ν η * ·) (integral_congr_ae (ae_of_all _ fun σ => ?_))
  change tableMean Q κ η (fun z => K (report h z) z) σ = _
  rw [tableMean_report Q κ h η K σ]
  change tableMean Q κ η (fun z => F z * H η z - guess Q κ ν F η * H η z) σ = _
  rw [tableMean_sub,tableMean_mul Q κ η hFm (fun y z he => hHo η y z fun i hi =>
    he i fun hi' => hi (hmd hi')) σ]
  change _ = (tableMean Q κ η F σ - guess Q κ ν F η) * tableMean Q κ η (H η) σ
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end

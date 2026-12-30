module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Table
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Off
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A signed estimate on separated windows extends with its original
constant to every compact off-plane exterior table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Multiple.Expansion.Window (Table)
open Recovery.Strong.Mesh (field)
open Equator.Rigid (Measured axialUnit axialUnit_limit normalizedLaw Growth)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The off-plane estimate tested on separated monomials. -/
def Away (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (a : ℕ → Spacing) (X : ℕ → Observable) (Q : FieldLaw 2) (R B : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : Table ι), A.compact → Separate A →
    (∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → R < radius x ∧ x 0 ≠ 0) →
    ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
      |∫ σ, X i σ * A.value (field S (axialUnit hν) (a i) σ) ∂ν.toMeasure| ≤
        B * Cube.l2 (normalizedLaw Q).toMeasure A.value + ε

theorem away {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {R₀ R U B : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto r atTop atTop)
    (hr' : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R₀))
    (hgap : 16*R₀ < R) (X : ∀ i, Wall.Test (r i)) (hU : 0 ≤ U)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ U) (hB : 0 ≤ B)
    (hAway : Away hν S a (fun i => (X i).val) Q R B) :
    Off.Away hν S a (fun i => (X i).val) Q R B := by
  intro ι _ A hA hout ε hε
  obtain ⟨D,hD,houtlaw⟩ := Stress.Fixed.Gap.Report.outside_control hν Current.bounded_twist
  let δ := ε / (B + D*U + 1)
  have hK : 0 < B + D*U + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg hB (mul_nonneg hD.le hU)) zero_lt_one
  have hδ : 0 < δ := div_pos hε hK
  have hbudget : (B + D*U + 1) * δ = ε := mul_div_cancel₀ _ hK.ne'
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hlim := axialUnit_limit hν hS hp ha hl (hg.unit hν hS hp hQ)
  have hm := hg.normalized_moments hν hS hp hQ (hw.primary hν hS hp hQ).2.1
  have hsep := (hr'.const_mul (16 : ℝ)).eventually_lt_const hgap
  obtain ⟨κ,_,A',hA',hs,hout',hn⟩ := Density.table hν hS hlim hm hsep A hA hout hδ
  let F (i : ℕ) := Cap.read S (axialUnit hν) (a i) A
  let F' (i : ℕ) := Cap.read S (axialUnit hν) (a i) A'
  let H (i : ℕ) := F i - F' i
  have hF (i : ℕ) : Continuous (F i) := Cap.continuous_read hS hA
  have hF' (i : ℕ) : Continuous (F' i) := Cap.continuous_read hS hA'
  have hH (i : ℕ) : Continuous (H i) := (hF i).sub (hF' i)
  have hclose : Cube.l2 (normalizedLaw Q).toMeasure A'.value ≤
      Cube.l2 (normalizedLaw Q).toMeasure A.value + δ := by
    refine le_of_tendsto_of_tendsto (Signal.norm_table hS hlim A')
      ((Signal.norm_table hS hlim A).add_const δ) ?_
    filter_upwards [hn] with i hi
    exact (Off.l2_le ν (hF i) (hF' i)).trans (add_le_add le_rfl (hi ν (Or.inr rfl)))
  filter_upwards [hr.eventually houtlaw, hr.eventually_gt_atTop 0, hsep, hn, hx,
    hAway A' hA' hs hout' δ hδ] with i hi hri hsi hni hxi ha'
  obtain ⟨q,hq,hqo⟩ := hi
  have hdF := Cap.outside (z := axialUnit hν) hS hA (fun j k y hy => (hout j k y hy).1) hsi
  have hdF' := Cap.outside (z := axialUnit hν) hS hA'
    (fun j k y hy => (hout' j k y hy).1) hsi
  have hdep : DependsOn (H i) {y | y - (0 : Site) ∉ box (8*r i)} := by
    intro σ τ hστ
    change F i σ - F' i σ = F i τ - F' i τ
    exact congrArg₂ (· - ·) (hdF hστ) (hdF' hστ)
  have hprice := hq.estimate hν hri (X i).property.1 (X i).property.2
    (IsBoundedObservable.of_continuous (hH i)) hdep
  have hz (σ : Ω) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext y
    simp only [QFTInfra.Lattice.MaximalCorrelation.translate, zero_add]
  simp only [hz] at hprice
  have he : |(∫ σ, (X i).val σ * F i σ ∂ν.toMeasure) -
      ∫ σ, (X i).val σ * F' i σ ∂ν.toMeasure| ≤ D*U*δ := by
    rw [← integral_sub (((X i).property.1.mul (.of_continuous (hF i))).integrable ν)
      (((X i).property.1.mul (.of_continuous (hF' i))).integrable ν)]
    simp only [← mul_sub]
    have hmean := (Cap.abs_mean q (hH i)).trans (hni q (Or.inl hqo))
    exact hprice.trans (mul_le_mul (mul_le_mul_of_nonneg_left hxi hD.le) hmean
      (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg hD.le hU))
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans he)).trans ?_
  refine (add_le_add le_rfl ha').trans ?_
  linarith only [mul_le_mul_of_nonneg_left hclose hB,hbudget]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end

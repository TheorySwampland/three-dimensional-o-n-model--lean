module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Off.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The off-plane bound extends to every compact exterior table.
A single cutoff controls the residual in both the exterior and full laws. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Off

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Equator.Rigid (Measured axialUnit axialUnit_limit normalizedLaw Growth)
open Stress.Multiple.Expansion.Window (Table)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private theorem bounded_memLp (q : ProbabilityMeasure Ω) {f : Observable}
    (hf : IsBoundedObservable f) : MemLp f 2 q.toMeasure := by
  obtain ⟨C,hC⟩ := hf.2
  exact MemLp.of_bound hf.1.aestronglyMeasurable C
    (.of_forall fun σ => by simpa only [Real.norm_eq_abs] using hC σ)

private theorem l2_le (q : ProbabilityMeasure Ω) {f g : Observable}
    (hf : Continuous f) (hg : Continuous g) :
    Cube.l2 q.toMeasure g ≤ Cube.l2 q.toMeasure f + Cube.l2 q.toMeasure (f-g) := by
  have hf' := bounded_memLp q (.of_continuous hf)
  have hg' := bounded_memLp q (.of_continuous hg)
  rw [Cube.l2_eq_norm hg', Cube.l2_eq_norm hf', Cube.l2_eq_norm (hf'.sub hg')]
  have he : hg'.toLp g = hf'.toLp f - (hf'.sub hg').toLp (f-g) := by
    rw [MemLp.toLp_sub hf' hg']
    abel
  rw [he]
  exact norm_sub_le _ _

theorem full {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {R₀ R U B : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto r atTop atTop)
    (hr' : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R₀))
    (hgap : 16*R₀ < R) (X : ∀ i, Wall.Test (r i)) (hU : 0 ≤ U)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ U) (hB : 0 ≤ B)
    (hAway : Away hν S a (fun i => (X i).val) Q R B) :
    Signal.Polynomial hν S a (fun i => (X i).val) Q R B := by
  intro ι _ A hA hout ε hε
  obtain ⟨D,hD,houtlaw⟩ := Stress.Fixed.Gap.Report.outside_control hν Current.bounded_twist
  let K := B + D*U + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (add_nonneg hB (mul_nonneg hD.le hU)) zero_lt_one
  let δ := ε / (3*K)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hK)
  have hδK : K * δ = ε/3 := by dsimp only [δ]; field_simp [hK.ne']
  have hbudget : B*δ + ε/3 + D*U*δ ≤ ε := by
    change (B+D*U+1) * δ = ε/3 at hδK
    nlinarith only [hδK, hδ.le, hε]
  obtain ⟨n, hn⟩ := (Cut.table hν hS hp hw ha hl hr' hgap A hA hout hδ).exists
  let A' := A.map (Cut.trim n)
  have hA' : A'.compact := Cut.table_compact hA n
  have hout' (j : ι) (k : Fin (A'.term j).n) (y : Point 2)
      (hy : y ∈ tsupport ⇑((A'.term j).f k)) : R < radius y ∧ y 0 ≠ 0 := by
    have h := Cut.table_support hA n j k hy
    exact ⟨hout j k y h.1,h.2⟩
  let F (i : ℕ) := Cap.read S (axialUnit hν) (a i) A
  let F' (i : ℕ) := Cap.read S (axialUnit hν) (a i) A'
  let H (i : ℕ) := F i - F' i
  have hF (i : ℕ) : Continuous (F i) := Cap.continuous_read hS hA
  have hF' (i : ℕ) : Continuous (F' i) := Cap.continuous_read hS hA'
  have hH (i : ℕ) : Continuous (H i) := (hF i).sub (hF' i)
  have hclose : Cube.l2 (normalizedLaw Q).toMeasure A'.value ≤
      Cube.l2 (normalizedLaw Q).toMeasure A.value + δ := by
    obtain ⟨_, hg⟩ := Growth.of_twist hν Current.bounded_twist
    have hQ : Q ∈ clusterLaws ν S p := ⟨a, ha, hl⟩
    have hlim := axialUnit_limit hν hS hp ha hl (hg.unit hν hS hp hQ)
    refine le_of_tendsto_of_tendsto (Signal.norm_table hS hlim A')
      ((Signal.norm_table hS hlim A).add_const δ) ?_
    filter_upwards [hn] with i hi
    exact (l2_le ν (hF i) (hF' i)).trans (add_le_add le_rfl (hi ν (Or.inr rfl)))
  have hsep := (hr'.const_mul (16 : ℝ)).eventually_lt_const hgap
  filter_upwards [hr.eventually houtlaw, hr.eventually_gt_atTop 0, hsep, hn, hx,
    hAway A' hA' hout' (ε/3) (div_pos hε (by norm_num))] with i hi hri hsi hni hxi ha'
  obtain ⟨q,hq,hqo⟩ := hi
  have hdF := Cap.outside (z := axialUnit hν) hS hA hout hsi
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
  have herror : |∫ σ, (X i).val σ * H i σ ∂ν.toMeasure| ≤ D*U*δ := by
    have hm : (∫ σ, |H i σ| ∂q.toMeasure) ≤ δ :=
      (Cap.abs_mean q (hH i)).trans (hni q (Or.inl hqo))
    exact hprice.trans (mul_le_mul (mul_le_mul_of_nonneg_left hxi hD.le) hm
      (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg hD.le hU))
  have hsplit : (∫ σ, (X i).val σ * F i σ ∂ν.toMeasure) =
      (∫ σ, (X i).val σ * F' i σ ∂ν.toMeasure) +
      (∫ σ, (X i).val σ * H i σ ∂ν.toMeasure) := by
    rw [← integral_add
      (((X i).property.1.mul (.of_continuous (hF' i))).integrable ν)
      (((X i).property.1.mul (.of_continuous (hH i))).integrable ν)]
    apply integral_congr_ae
    exact .of_forall fun σ => by
      change (X i).val σ * F i σ = (X i).val σ * F' i σ + (X i).val σ * (F i σ - F' i σ)
      ring
  change |∫ σ, (X i).val σ * F i σ ∂ν.toMeasure| ≤ _
  rw [hsplit]
  refine (abs_add_le ..).trans ((add_le_add ha' herror).trans ?_)
  have hnorm := mul_le_mul_of_nonneg_left hclose hB
  nlinarith only [hnorm, hbudget]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Off

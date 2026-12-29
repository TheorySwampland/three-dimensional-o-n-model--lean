module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Correction.Realize

/-! A fixed finite target family produces the exact projected
correction with one degree and coefficient bound for all large widths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Gap.Screen.Mode
open Stress.Fixed.Construction.Response (mesh)
open Stress.Insertion.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B : ℝ} [FiniteDimensional ℝ (low K Δ)]

theorem correction (hν : IsFreeBoundaryState betaChi ν)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hu : ∃ L : ℝ, 0 < L ∧ ∀ᶠ r : ℕ in atTop,
      (z (mesh r)).val^2 * boxSum ν r ≤ L*(r:ℝ)^3) (hB : 0 < B) :
    ∃ (d : ℕ) (C b : ℝ), 0 < C ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      ∀ δ : ℝ, 0 < δ → δ ≤ b →
      ∀ v : Hilbert K Δ, ‖v‖ ≤ B → project K Δ v ∈ span K Δ →
        ∃ Q : Poly r, Q.Bound ν d C ∧ Q.OddBoth ∧
          project K Δ (input K Δ z δ Q) = project K Δ v := by
  obtain ⟨m,p,A,ε,hA,he,hcorr⟩ := selection (basisMap K Δ)
  choose D b hD hb hv using fun i => Barrier.realize hν hc hu (p i) he
  obtain ⟨ρ,hρ,hb'⟩ := (show ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ ≤ b i from by
    have ht : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i, ρ ≤ b i :=
      eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hb i))
    exact ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and ht).exists)
  let D' := A*B + ∑ i, D i
  let d := m + ∑ i, (p i).size
  have hD₁ : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => (hD i).le
  have hD' : A*B ≤ D' := le_add_of_nonneg_right hD₁
  refine ⟨d,D',ρ,(mul_pos hA hB).trans_le hD',hρ,?_⟩
  filter_upwards [eventually_all.mpr hv,eventually_gt_atTop 0]
    with r hr hr' δ hδ hd v hnorm hv'
  choose P hP ho hfit using hr
  let Y := fun i => project K Δ (near K Δ z δ (P i))
  have hh (i) : ‖Y i - basisMap K Δ (p i)‖ ≤ ε := by
    unfold Y basisMap
    rw [← map_sub]
    exact (project_norm _).trans (hfit i δ hδ (hd.trans (hb' i)))
  obtain ⟨c,hcost,heq⟩ := hcorr Y (fun i => near_span hr' hδ (ho i)) hh _ hv'
  refine ⟨⟨m,c,P⟩,⟨Nat.le_add_right ..,?_,?_⟩,fun i _ => ho i,?_⟩
  · intro i
    exact (hcost i).trans ((mul_le_mul_of_nonneg_left
      ((project_norm v).trans hnorm) hA.le).trans hD')
  · intro i
    have hdi : (p i).size ≤ d := le_add_of_le_right
      (Finset.single_le_sum (f := fun j => (p j).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
    have hi : D i ≤ D' := le_add_of_nonneg_of_le (mul_pos hA hB).le
      (Finset.single_le_sum (f := D) (fun j _ => (hD j).le) (Finset.mem_univ i))
    exact ⟨(hP i).degree.trans hdi,fun j x => ((hP i).weight j x).trans
      (div_le_div_of_nonneg_right hi (Report.unit_pos hν hr').le)⟩
  · simp only [input,table,map_sum,map_smul]
    exact heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

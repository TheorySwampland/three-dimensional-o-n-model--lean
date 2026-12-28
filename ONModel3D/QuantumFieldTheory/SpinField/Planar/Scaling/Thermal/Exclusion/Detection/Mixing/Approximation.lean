module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Dual
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Only the inner wall is approximated. Its continuous approximants
retain the exact support and range of the test. Densities may be
unnormalized and the outer wall need only be Borel measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction.WallGate (approx)
open Wall (Observable Pair rim vacuum)
open NonGaussian (betaChi)
open scoped Topology

variable {p : Pair} {S T : Set Site} {a b : FunctionOnSpins} {ε : ℝ}

theorem Test.approximate (ha : Test S a) :
    ∃ g : ℕ → Observable, (∀ n, Test S (g n)) ∧
      ∀ᵐ σ ∂vacuum, Tendsto (fun n => g n σ) atTop (𝓝 (a σ)) := by
  have hb : Stress.Fixed.IsBoundedObservable a :=
    ⟨ha.measurable,1,fun σ => by rw [← Real.norm_eq_abs]; exact ha.norm_le σ⟩
  obtain ⟨_,f,hc,hd,_,hl,_⟩ := approx (XY.freeState betaChi) (XY.freeState betaChi) hb ha.depends
  let cut (x : ℝ) := max 0 (min 1 x)
  have hcut : Continuous cut := continuous_const.max (continuous_const.min continuous_id)
  refine ⟨fun n => ⟨_,hcut.comp (hc n)⟩,fun n =>
    ⟨(hcut.comp (hc n)).measurable,fun _ _ he => congrArg cut (hd n he),
      fun _ => ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩⟩,?_⟩
  filter_upwards [hl] with σ hσ
  have he : cut (a σ) = a σ := by
    unfold cut
    rw [min_eq_right (ha.mem σ).2,max_eq_right (ha.mem σ).1]
  have h := (hcut.tendsto _).comp hσ
  rw [he] at h
  exact h

theorem Test.integrable (ha : Test S a) (p : Pair) :
    Integrable (p.product * a) vacuum :=
  p.product_integrable.mul_bdd ha.measurable.aestronglyMeasurable (.of_forall ha.norm_le)

theorem value_one (p : Pair) : value p (fun _ => 1) = (source p).real Set.univ := by
  rw [value,total]
  simp only [mul_one]
  exact p.total

theorem Test.nonneg (ha : Test S a) (p : Pair) : 0 ≤ value p a :=
  integral_nonneg fun σ => mul_nonneg (p.product_nonneg σ) (ha.mem σ).1

theorem Test.le_mass (ha : Test S a) (p : Pair) : value p a ≤ (source p).real Set.univ := by
  rw [← value_one,value,value]
  simp only [mul_one]
  exact integral_mono (ha.integrable p) p.product_integrable fun σ =>
    mul_le_of_le_one_right (p.product_nonneg σ) (ha.mem σ).2

private theorem converge {g : ℕ → Observable} (hg : ∀ n, Test S (g n))
    (hl : ∀ᵐ σ ∂vacuum, Tendsto (fun n => g n σ) atTop (𝓝 (a σ)))
    (hb : Test T b) :
    Tendsto (fun n => value p (⇑(g n) * b)) atTop (𝓝 (value p (a*b))) := by
  have rearrange (σ) (x : ℝ) :
      p.product σ * (x * b σ) = p.product σ * b σ * x := by ring
  simp only [value,Pi.mul_apply,rearrange]
  refine tendsto_integral_of_dominated_convergence (fun σ => ‖p.product σ * b σ‖)
    (fun n => ((p.product_measurable.mul hb.measurable).mul
      (g n).continuous.measurable).aestronglyMeasurable) (hb.integrable p).norm ?_ ?_
  · exact fun n => .of_forall fun σ => by
      rw [norm_mul _ (g n σ)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hg n).norm_le σ)
  · exact hl.mono fun σ hσ => hσ.const_mul _

theorem bound_of_continuous
    (h : ∀ f : Observable, Test (rim p.A : Set Site) f →
      ∀ b, Test (rim p.D : Set Site) b →
      value p (⇑f * b) ≤ value p f * value p b + ε) : Bound p ε := by
  intro a b ha hb
  obtain ⟨g,hg,hl⟩ := ha.approximate
  have hv : Tendsto (fun n => value p (g n)) atTop (𝓝 (value p a)) := by
    simpa only [show (fun _ : SpinConfiguration 2 => (1:ℝ)) = (1:FunctionOnSpins) from rfl,
      mul_one] using (converge (p := p) hg hl (Test.one Set.univ))
  exact le_of_tendsto_of_tendsto' (converge hg hl hb)
    ((hv.mul_const _).add_const _) fun n => h (g n) (hg n) b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

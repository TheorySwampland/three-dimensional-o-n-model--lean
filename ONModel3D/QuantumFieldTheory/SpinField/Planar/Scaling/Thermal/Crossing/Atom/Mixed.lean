module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! Polarizing the double collision at a single law only needs the
integrability supplied by the real component moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom

open Critical Filter MeasureTheory QFTInfra.Foundation
open Collision (DoubleCollision HasProducts MixedLimit moment)
open Collision.Split (subset_window)
open Collision.Split.Polarization (moment_expand scale_repeat)
open scoped Topology

variable {σ : FieldLaw 2} {M : MomentFamily 2}

theorem products (hm : RepresentsMoments σ M) : HasProducts σ := by
  intro k g
  let F (i : Fin k) (j : Fin 2) := componentTest (N := 2) j (projectTest (N := 2) j (g i))
  have he (ω : Field 2) : (∏ i, ω (g i)) = ∑ l : Fin k → Fin 2, ∏ i, ω (F i (l i)) := by
    rw [← Fintype.prod_sum fun i j => ω (F i j)]
    simp only [F, ← map_sum]
    exact Finset.prod_congr rfl fun i _ => congrArg ω (sum_component_project (g i)).symm
  simp_rw [he]
  exact integrable_finsetSum _ fun l _ => (hm k l (fun i => projectTest (N := 2) (l i) (g i))).1

theorem mixed (hm : RepresentsMoments σ M) (hd : DoubleCollision σ)
    {x y : Point 2} (hx : x ≠ y) : MixedLimit σ 2 x y 0 := by
  intro f g hf hg
  simp_rw [moment_expand (products hm)]
  have hzero (s t : Finset (Fin 2)) :
      Tendsto (fun j => moment σ (List.replicate 2 (∑ i ∈ s, f i j))
        (List.replicate 2 (∑ i ∈ t, g i j))) atTop (𝓝 0) := by
    obtain ⟨F,hF,hf'⟩ := subset_window hf s
    obtain ⟨G,hG,hg'⟩ := subset_window hg t
    simp only [hf', hg', scale_repeat]
    simpa only [List.replicate_succ, List.replicate_zero, mul_zero] using
      (hd x y hx F G hF hG).const_mul (((s.card : ℝ) : ℂ)^2 * ((t.card : ℝ) : ℂ)^2)
  simpa only [mul_zero, Finset.sum_const_zero, Complex.ofReal_zero] using
    tendsto_finsetSum Finset.univ fun s _ => tendsto_finsetSum Finset.univ fun t _ =>
      (hzero sᶜ tᶜ).const_mul (Collision.Split.Polarization.coefficient s *
        starRingEnd ℂ (Collision.Split.Polarization.coefficient t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom

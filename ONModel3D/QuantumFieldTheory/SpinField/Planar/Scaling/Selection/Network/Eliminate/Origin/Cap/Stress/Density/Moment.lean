module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
import NonzeroQFT.AngularVolume
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! The sum of the discarded pair moments tends to zero. Inside the
integral it is the original density multiplied by the discarded partition
weight on each half of the configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density.Cover

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Interaction (Kernel)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {n k : ℕ} {μ : FieldLaw 2} {K : Kernel 2} {g : Fin (n+n) → RealTest}
    (P : Cover k)

def mass (μ : FieldLaw 2) (g : Fin (n+n) → RealTest) : ℝ :=
  ∑ u ∈ P.lost n, ∑ v ∈ P.lost n, mixedMoment μ (fun j =>
    componentTest (N := 2) 0 (P.resolve (Fin.append u v) g j))

def density (K : Kernel 2) (g : Fin (n+n) → RealTest) (x : Config 2 (n+n)) : ℝ :=
  (K _ (fun _ => 0) x * ∏ j, g j (x j)) *
    (P.missed (x ∘ Fin.castAdd n) * P.missed (x ∘ Fin.natAdd n))

theorem density_integral (hm : RepresentsCompactMoments μ K)
    (hg : ∀ i, HasCompactSupport ⇑(g i)) :
    Integrable (P.density K g) ∧ P.mass μ g = ∫ x, P.density K g x := by
  let F (u v : P.Label n) := P.resolve (Fin.append u v) g
  let A (u v : P.Label n) (x : Config 2 (n+n)) :=
    K _ (fun _ => 0) x * ∏ j, F u v j (x j)
  have hA (u v : P.Label n) := hm (n+n) (fun _ => 0) (F u v)
    (P.resolve_compact (Fin.append u v) hg)
  have hi (u v) : Integrable (A u v) := (hA u v).1
  have he : P.density K g = fun x => ∑ u ∈ P.lost n, ∑ v ∈ P.lost n, A u v x := by
    funext x
    rw [density,missed,missed,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [A,F,resolve,P.piece_apply _ (hg _),Finset.prod_mul_distrib]
    rw [Fin.prod_univ_add (fun i => P.weight (Fin.append u v i) (x i))]
    simp only [Fin.append_left,Fin.append_right,Function.comp_apply]
    ring
  have hi' (u) : Integrable (fun x => ∑ v ∈ P.lost n, A u v x) :=
    integrable_finsetSum _ fun v _ => hi u v
  rw [he]
  refine ⟨integrable_finsetSum _ fun u _ => hi' u,?_⟩
  rw [integral_finsetSum _ (fun u _ => hi' u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  exact Finset.sum_congr rfl fun v _ => (hA u v).2

theorem mass_zero (p : ∀ k, Cover k) (hm : RepresentsCompactMoments μ K)
    (hg : ∀ i, HasCompactSupport ⇑(g i)) :
    Tendsto (fun k => (p k).mass μ g) atTop (𝓝 0) := by
  have h k := (p k).density_integral hm hg
  simp_rw [fun k => (h k).2]
  let A (x : Config 2 (n+n)) := K _ (fun _ => 0) x * ∏ i, g i (x i)
  have hi : Integrable A := (hm _ (fun _ => 0) g hg).1
  have hbound (k) (x : Config 2 (n+n)) : ‖(p k).density K g x‖ ≤ ‖A x‖ := by
    have h₁ := (p k).missed_mem (x ∘ Fin.castAdd n)
    have h₂ := (p k).missed_mem (x ∘ Fin.natAdd n)
    rw [density,norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
    exact (mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2
  have hz : ∀ᵐ x : Config 2 (n+n), Tendsto (fun k => (p k).density K g x) atTop (𝓝 0) := by
    filter_upwards [ae_injective_config (n+n)] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [missed_zero p (hx.comp (Fin.castAdd_injective n n))] with k hk
    rw [density,hk,zero_mul,mul_zero]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) (fun x => ‖A x‖) (fun k => (h k).1.aestronglyMeasurable)
    hi.norm (fun k => .of_forall (hbound k)) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density.Cover
end

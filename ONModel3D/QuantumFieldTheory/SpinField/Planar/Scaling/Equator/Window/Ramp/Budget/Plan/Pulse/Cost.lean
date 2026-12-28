module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Cost
import Mathlib.Tactic.Ring

/-! # Information price of one magnetic window

The history is the original three-part record of true spins, Gaussian
reports and old trials. The linear term uses exactly the uniform mass
of the new window at each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open Magnetic

variable {ν : Channel.State} {U J P : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag}

theorem cmi (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hs : j.2.1 ⊆ U) (hn : j ∉ A) (k : ℕ) :
    UniqueCFT.Entropy.cmi (H ν X) (old (truth P)) (labels (White.labels J D) A) (fresh {j}) ≤
      24 * error ν j k + 6 * j.2.2^2 *
        ∑ x ∈ j.2.1, (∑ i : Fin 2, ∫ p,
          ((∫ σ, Channel.signal x σ i ∂(state ν X U (J ∪ P) D A p).toMeasure) -
            ∫ σ, Channel.signal x σ i ∂(state ν X U J D A p).toMeasure)^2 ∂Magnetic.law ν X A) /
          (j.2.1.card:ℝ) := by
  let T := state ν X U (J ∪ P) D A
  let S := state ν X U J D A
  let f := fun x i p => (mean (T p) x i - mean (S p) x i)^2
  have hi (x i) : Integrable (f x i) (Magnetic.law ν X A) :=
    integrable_difference ν X U (J ∪ P) J D A x i
  have ht (x) : Integrable (fun p => (∑ i, f x i p) / (j.2.1.card:ℝ)) (Magnetic.law ν X A) :=
    (integrable_finsetSum _ fun i _ => hi x i).div_const _
  have hh := integrable_finsetSum j.2.1 fun x _ => ht x
  obtain ⟨he,he'⟩ := error_integral hν X (union_subset hj hp) hd ha hs k
  obtain ⟨hg,hg'⟩ := error_integral hν X hj hd ha hs k
  obtain ⟨hc,hc'⟩ := cmi_bitCost hν X hp hj hd ha hs hn
  rw [hc']
  refine (integral_mono hc (((he.add hg).const_mul 12).add (hh.const_mul (6 * j.2.2^2)))
    (fun p => bound (T p) (S p) j k
      (prediction_bound ν X U (J ∪ P) D A p j) (prediction_bound ν X U J D A p j))).trans_eq ?_
  refine (integral_add ((he.add hg).const_mul 12) (hh.const_mul (6 * j.2.2^2))).trans ?_
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ (fun x _ => ht x)]
  simp only [Pi.add_apply]
  rw [integral_add he hg,he',hg']
  congr 1
  · ring
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_div,integral_finsetSum _ (fun i _ => hi x i)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end

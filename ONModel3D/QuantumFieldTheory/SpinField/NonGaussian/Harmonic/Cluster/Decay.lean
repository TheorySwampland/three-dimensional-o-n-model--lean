module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Reading

/-! Both normalized pair profiles vanish at infinity. Apply clustering to singleton words before using the internal charge selection rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

open Pair (Mode profile)
variable [f.NeBot]

theorem decay (h : Limit.Joint ν η f v) (b : Mode) {β : Type*} {g : Filter β}
    {Z : β → Point 2} (hz : Tendsto (fun t => ‖Z t‖) g atTop) :
    Tendsto (fun t => profile ν f v b (Z t)) g (𝓝 0) := by
  let q := positiveLabel b
  let Q (_ : Fin 1) := q
  let O (_ : Fin 1) : Fin 2 := 0
  let W (_ : Fin 1) : Point 2 := 0
  have hi : Function.Injective W := fun _ _ _ => Subsingleton.elim _ _
  have hm : Tendsto (fun t => ‖-Z t‖) g atTop := by simpa only [norm_neg] using hz
  have hu := (cluster h Q O Q O hi hi hm).const_mul 2
  have hw : Cartesian.limit ν f v Q O W = 0 := zero h q W
  rw [hw,mul_zero,mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [hz.eventually (eventually_gt_atTop 0)] with t ht
  have ht' : (0:Point 2) ≠ -Z t := Ne.symm (neg_ne_zero.mpr (norm_pos_iff.mp ht))
  have h₁ : Fin.append Q Q = ![q,q] := by funext j; fin_cases j <;> rfl
  have h₂ : Fin.append O O = ![0,0] := by funext j; fin_cases j <;> rfl
  have h₃ : Fin.append W (fun j => -Z t + W j) = ![0,-Z t] := by
    simp only [W,add_zero]
    funext j; fin_cases j <;> rfl
  rw [h₁,h₂,h₃]
  simpa only [zero_sub,neg_neg] using two_value h b ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end

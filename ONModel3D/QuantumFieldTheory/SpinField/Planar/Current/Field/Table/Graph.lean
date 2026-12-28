module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Word
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-! Balanced physical Fourier tables on the augmented graph. The
common phase of the field vertex cancels exactly when the two lists
of labels have equal length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open NonGaussian StatisticalMechanics
open PhaseDiagram PhaseDiagram.Decay
open Susceptibility.Average (Rotor)
open FixedCenter.Large.Plane (integral_points)
open LayerBridge.Capacity (exchange)
open Trail (word word_div)

variable {I V E : Type}

theorem word_relative (p : I → V) (P : Multiset I) (z : Option V → Circle) :
    word p P (Rotor.relative V z) = word (some ∘ p) P z / z none ^ P.card := by
  induction P using Multiset.induction_on with
  | empty => simp [word]
  | cons x P ih =>
    simp only [word,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
    change (z (some (p x)) / z none) * word p P (Rotor.relative V z) =
      z (some (p x)) * word (some ∘ p) P z / z none ^ (P.card+1)
    rw [pow_succ']
    rw [ih,div_mul_div_comm]

variable [DecidableEq V] [Fintype V] [Fintype E] (g : Bridge.Graph V E)

omit [DecidableEq V] in
theorem graph_read (q : XY.Charge V) :
    XY.fourier g.charge g.coupling q =
      LeeYang.mean (exchange g.left g.right g.coupling)
        (fun σ : V → Spin 2 => XY.re (q (XY.points V σ))) := by
  have he (σ : V → Spin 2) : XY.angleWeight g.charge g.coupling 1 (XY.points V σ) =
      Real.exp (exchange g.left g.right g.coupling σ) := by
    rw [XY.angleWeight,exchange]
    simp only [Pi.one_apply,mul_one,XY.inner_eq]
    rfl
  rw [XY.fourier_eq,XY.angleAverage,XY.partition,integral_points,integral_points]
  simp only [he,XY.realTest,ContinuousMap.coe_mk,mul_one]
  rfl

theorem site_eq (p : I → V) (P M : Multiset I) :
    Product.Swap.siteTable g.left g.right g.coupling (N := 2) 0 1 (P.map p) (M.map p) =
      XY.fourier g.charge g.coupling (word p P / word p M) := by
  rw [Product.Swap.siteTable,Product.table,graph_read]
  refine congrArg _ (funext fun σ => ?_)
  simp only [Product.labels,Multiset.map_map,Function.comp_def,Product.Swap.value_point,
    XY.re,word_div]

theorem rotor_eq (R : Rotor V E) (p : I → V) (P M : Multiset I) :
    Product.Swap.siteTable R.graph.left R.graph.right R.graph.coupling (N := 2) 0 1
      (P.map (some ∘ p)) (M.map (some ∘ p)) =
      if P.card = M.card then R.read (word p P / word p M) else 0 := by
  split
  · next h =>
    rw [site_eq]
    refine Ghost.read R _ _ fun z => ?_
    change word (some ∘ p) P z / word (some ∘ p) M z =
      word p P (Rotor.relative V z) / word p M (Rotor.relative V z)
    rw [word_relative,word_relative,h,div_div_div_cancel_right]
  · next h =>
    rw [Product.Swap.siteTable]
    exact Product.table_zero (by decide) (by simpa only [Multiset.card_map] using h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
end

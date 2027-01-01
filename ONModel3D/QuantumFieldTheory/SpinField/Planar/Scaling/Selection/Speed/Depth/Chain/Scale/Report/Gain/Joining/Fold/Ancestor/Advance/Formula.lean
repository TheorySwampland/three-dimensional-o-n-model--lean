module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Coefficient

/-! Discard the constant output only after coupling it to the signed posterior response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine le_combine)
open Meet.Taylor (kernel table response)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Marginal (energySeries energy_zero)
open Marginal.Grade (ray)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x)

open Update.Power (extract update)

theorem extract_constant (a : ℝ) (n : ℕ) :
    extract ((n+1)^2) (n+1) (fun _ => a) = 0 := by
  have h := Update.Power.weight_power (Nat.zero_le ((n+1)^2)) (n+1)
  simp only [pow_zero,mul_one,ite_eq_right (Nat.zero_ne_add_one n)] at h
  rw [extract]
  simp only [smul_eq_mul,← sum_mul,h,zero_mul]

theorem formula (ht : K.push p = q) (y : ℕ → Pair A s) (f : Test A s) (n : ℕ) :
    coeff (n+1) (weighted (Update.average hq s) (fun j => (y j).2)
      (Posterior.projection hc hp y (le_refl s) (fun x => C (f x)))) =
    (∑ d ∈ range (n+1), extract ((n+1)^2) (n+1)
      (fun t => update hc hp hq s d (Jet.curve y (n+1) t))).2 f := by
  have he := (patch hc hp hq y f (n+1)).coefficient
  rw [sum_range_succ'] at he
  simp only [coupled_zero hc hp hq ht,coupled_succ,extract_constant,add_zero] at he
  simp only [extract,Prod.snd_sum,Prod.smul_snd,LinearMap.sum_apply,LinearMap.smul_apply] at he ⊢
  exact he

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end

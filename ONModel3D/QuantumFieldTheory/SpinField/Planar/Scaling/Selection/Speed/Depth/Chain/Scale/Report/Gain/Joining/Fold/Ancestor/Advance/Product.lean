module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Couple

/-! Collect test coefficients before reading the outgoing row, including its constant coefficient. -/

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

theorem terms_product (a b c : Direction) (d : ℕ) :
    coeff d (a * (b * c)) =
      ∑ j ∈ range (d+1), coeff (d-j) (a * (C (coeff j b) * c)) := by
  rw [mul_left_comm a,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm a,coeff_C_mul]

theorem projected_terms (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) (y : ℕ → Pair A s)
    (h : n ≤ s) (g : Word A n → Direction) (d : ℕ) :
    coeff d (weighted R F (Posterior.projection hc hp y h g)) =
      ∑ j ∈ range (d+1), coeff (d-j)
        (weighted R F (Posterior.projection hc hp y h (fun z => C (coeff j (g z))))) := by
  simp only [weighted,Posterior.projection,Grade.weighted_sum,mul_sum,map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => terms_product _ _ _ d

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end

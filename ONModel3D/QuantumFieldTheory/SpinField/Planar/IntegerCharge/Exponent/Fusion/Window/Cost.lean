module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Fee
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell

/-! A bound for the diagonal of the normalized Gram matrix which
depends on the chosen window but not on its scale or the end scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Estimate (Pair green)
open Gram (physical g f b)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

open Ordered
variable {P Q : Pair} {p q C B H : ℝ} {i j : Item H}

theorem bill_nonneg (μ : FieldLaw 2) (Δ H B : ℝ) (w : Item H) :
    0 ≤ bill μ Δ H B w := by
  unfold bill normFee cost Estimate.ratio spread
  positivity

theorem estimate (h : Quad.Data ν S z μ Δ α) (hb : Estimate.Book ν z Δ α C)
    (hB : Budget Δ α H C B) (hP : Shape H P) (hQ : Shape H Q) (hp : 0 < p) (hq : 0 < q)
    (hi : Valid H p i.1 q) :
    ∀ᶠ k : ℕ in atTop, ∀ W : Plan, Fits ν z μ Δ k i.1 W i.2.Y →
      actual ν z Δ α P Q p q i.1 i.1 k W W ≤ bill μ Δ H B i := by
  have hs := hi.1
  have hc := (region_compact i.2.good).image (continuous_const_smul i.1)
  have he := diagonal h hb hB (hP.scale hp) (hQ.scale hq) hs hi.2.1 hi.2.2 hc
    (by rintro _ ⟨X,hX,rfl⟩; exact (i.2.shell X hX).scale hs)
  have hf := fee_pos Δ α hp hq
  have hg := Estimate.green_pos Δ hs
  filter_upwards [he] with k hk W hw
  rw [actual,div_le_iff₀ (by positivity)]
  refine (form_le h.free z hw.1 hk).trans ?_
  unfold bill normFee
  exact (mul_le_mul_of_nonneg_left hw.2 (by unfold Estimate.ratio spread; positivity)).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
end

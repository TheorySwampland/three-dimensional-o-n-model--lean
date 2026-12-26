module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Pick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Cross

/-! One positive kernel for all intermediate scales between two
fixed endpoints. The construction keeps only the diagonal bound and
the three-factor inequalities of the finite Gram matrices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Scaling Scaling.Collision Filter
open Estimate (Pair)
variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

open Ordered
variable {P Q : Pair} {p q C B H : ℝ} {i j : Item H}

theorem kernel (h : Quad.Data ν S z μ Δ α) (hb : Estimate.Book ν z Δ α C)
    (hB : Budget Δ α H C B) (hP : Shape H P) (hQ : Shape H Q) (hp : 0 < p) (hq : 0 < q) :
    ∃ K : Item H → Item H → ℝ, Bounded (bill μ Δ H B) K ∧
      Comparison ν z Δ α H B p q P Q K := by
  let A := grid (H := H) ν z μ Δ α p q P Q
  have hd (w : Item H) : ∀ᶠ k in atTop, A k w w ≤ bill μ Δ H B w := by
    by_cases hw : Valid H p w.1 q
    · filter_upwards [estimate h hb hB hP hQ hp hq hw,picked h w hw.1] with k hk hv
      rw [show A k w w = _ from grid_eq ν z μ Δ α P Q k hw hw]
      exact hk _ hv
    · filter_upwards with k
      simpa only [A,grid,factor,ite_eq_right hw,zero_mul,zero_div] using
        bill_nonneg μ Δ H B w
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨K,hk,ht⟩ := Bounded.cluster L (A := A)
    (Eventually.of_forall (grid_psd h.free z μ Δ α hp hq P Q))
    (Eventually.of_forall (grid_symm h.free z μ Δ α p q P Q))
    (fun w => (hd w).filter_mono hL)
  refine ⟨K,hk,?_⟩
  intro i j hi hj hij a r ha
  apply le_of_tendsto (((ht i j).sub_const a).abs)
  apply Eventually.filter_mono hL
  filter_upwards [cross h hb hB hP hQ hp hq hi hj hij ha,
    picked h i hi.1,picked h j hj.1] with k h₁ h₂ h₃
  rw [show A k i j = _ from grid_eq ν z μ Δ α P Q k hi hj]
  exact h₁ _ _ h₂ h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

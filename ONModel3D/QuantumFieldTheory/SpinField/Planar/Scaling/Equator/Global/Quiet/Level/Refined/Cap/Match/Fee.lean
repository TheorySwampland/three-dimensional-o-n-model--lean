module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Domain
import Mathlib.Tactic.Positivity

/-! The Hilbert bound on the complete fee retains the original
polynomial price, independently of the paired state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open Filter Real Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Quarter (Pairs test)
open Cap.Row (self)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {F : H → ℝ}
    {C k R : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

open UniqueCFT.Entropy.PulseWord.Algebra (join join_mono Factor chargeAt_mono)
open Refined.Blend (Growth fee)
open Refined.Form (Triple Domain)
open scoped ENNReal

variable [TopologicalSpace.SeparableSpace H] {D A L X : VonNeumannAlgebra H} {m : ℕ}

theorem conditional (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (g : Growth B Ω D A L C m) (hc : 0 ≤ C) (t : Triple D A L)
    (hi : join (join D A) L ≤ B) :
    Represents u v (fee D A L Ω) (162*(C+8)*Projection.budget (m+1)) := by
  obtain ⟨S,hS⟩ := t.right
  refine limit (fun n => factor u v hΩ g hc t hi (hS.factor n) (hS.subset n))
    (fun x a hx h => ?_)
  have ht := t.tendsto_test hS hΩ (domain hΩ hx h g hc t hi)
  exact ht.congr fun n =>
    (Transfer.test_eq (Transfer.restrict t (hS.factor n) (hS.subset n)) (hS.factor n) hx).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end

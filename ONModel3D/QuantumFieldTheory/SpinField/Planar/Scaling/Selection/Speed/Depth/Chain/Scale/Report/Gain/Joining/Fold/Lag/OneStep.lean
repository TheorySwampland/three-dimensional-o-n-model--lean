module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.CellTime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Update
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Take the two actual integer cutoffs and pay the volume and the common parent normalization at any fixed exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Potential.Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm Direction)
open PowerSeries (coeff C)
open Potential
open Actual.Ancestor.Insert (before after)
open Reverse (Test)



theorem one_step (d : Directions p B)
    (hnative : ∀ n, Native g hκ p.lower (fun s => p.R s+1) p.Y p.F n)
    {J : ℕ → ℝ} (hw : Horizon.Wide g l w J (cellScale j) p.R S)
    (k b L P : ℕ) :
    ∀ᶠ s in l, ∀ n : ℕ, j s^2 ≤ n → n ≤ ⌈exp ((b:ℝ)*j s)⌉₊ →
      ∃ hn : combine n m ≤ S (move (-(j s:ℤ)) s), ∃ hu : j s^2 ≤ n, ∃ hv : (j s-1)^2 ≤ n,
      ∀ x, ‖x‖ ≤ 1 → ∀ ξ, ‖ξ‖ ≤ 1 → ∀ f : Test A n, (∀ y, |f y| ≤ 1) →
      ∀ h ≤ k, ∀ W : Direction, ∀ ρ : ℝ, |ρ^3| * testNorm k 1 W ≤ exp ((L:ℝ)*j s) →
        |(∑ c : ↥(box m), coeff h (C (((width m:ℝ)*ρ)^3) *
          (W * inCell hκ p.lower v.interior p.F (d.columnAt ξ) (move (-(j s:ℤ)) s) x (p.R (move (-(j s:ℤ)) s)) hn hu f c))) -
          Fintype.card (↥(box m)) * coeff h (C (ρ^3) * (W *
            after hκ p.lower p.F (d.columnAt ξ) (move (-(j s:ℤ)) s) x (p.R (move (-(j s:ℤ)) s))
              ((le_combine n m).trans hn) hv f))| ≤
          Fintype.card (↥(box m)) * exp (-(P:ℝ)*j s) := by
  obtain ⟨ht,hr⟩ := cell_position hw
  have h₀ := averaged_step d hnative ht hw.active hr k (2*b) (2*(P+L))
  filter_upwards [h₀,(cell_top hw).eventually_ge_atTop 4] with s hs hj n hu hn
  have hdim : (4:ℝ) ≤ j s := by exact_mod_cast hj
  have h₁ : n ≤ radius (cellScale j) (2*b) s := by
    refine hn.trans (Nat.ceil_mono (Real.exp_le_exp.mpr ?_))
    rw [cell_log,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hdim (Nat.cast_nonneg (α := ℝ) b),Nat.cast_nonneg (α := ℝ) b]
  obtain ⟨ha,h⟩ := hs n h₁
  have h₂ := Nat.pow_le_pow_left (Nat.sub_le (j s) 1) 2
  have h₃ : window (cellScale j) s ^ 2 ≤ (((j s-1)^2:ℕ):ℝ) := by
    rw [cell_log,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ j s),Nat.cast_one]
  have hv := h₂.trans hu
  refine ⟨ha,hu,hv,fun x hx ξ hξ f hf i hi W ρ hW => ?_⟩
  have hh := h hu hv (h₃.trans (Nat.cast_le.mpr h₂)) h₃ x hx ξ hξ f hf i hi W ρ
  exact hh.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hW
    (pow_nonneg (Real.exp_pos _).le _)).trans (cell_error hj L P)) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end

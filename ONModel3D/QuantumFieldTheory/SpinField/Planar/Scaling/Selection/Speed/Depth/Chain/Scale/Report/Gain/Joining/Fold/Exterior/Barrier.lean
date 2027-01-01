module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Release
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exponential estimate for an observable of half the box, with an arbitrary hidden core. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier Chain.Scale.Report.Gain.Ladder

open Chain.Scale.Report.Gain.Carrier.Balance
open Finset MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Reading (project)
open UniqueCFT.Report (Law)
open Ladder (Level Table)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X A : Type} [Fintype X] {m n N L : ℕ} {b : Site → X → A}
    {D : Sensor X 0 L} {ν : ProbabilityMeasure Ω}
variable {B : Type} [Fintype B] {κ : Site → Level X B}

open Real (exp)

theorem barrier (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {X A B : Type} [Fintype X] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      {m n N L : ℕ} {D : Sensor X 0 L} {κ : Site → Level X B} {b : Site → X → A},
      Padding b κ → ∀ h : box n ⊆ box N, m+16 ≤ n → 2*m ≤ n → (Ladder.through D κ).Small n (domain n \ box m) δ →
      Barrier (field ν D (box N)) b m h (C * exp (-(c*n))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,hs⟩ := Exterior.separation hν
  obtain ⟨E,hE,hd⟩ := power_decay 2 (half_pos hc)
  refine ⟨δ,C*E,c/2/2,hδ,by positivity,by positivity,?_⟩
  intro X A B _ _ _ _ m n N L D κ b a h hn hmn ho F hf hF
  let G : Table X B N → ℝ := fun z => F (Prod.fst ∘ z)
  have hG : ReadsOn (fun i : ↥(box N) => i.val ∈ (box m : Set Site)) G :=
    fun _ _ e => hF _ _ fun i hi => congrArg Prod.fst (e i hi)
  let g : Word B n → ℝ := Ladder.guess D κ ν G
  refine ⟨padGuess κ h g,a.sees h g,fun H hh hH => ?_⟩
  let J := fun (η : Word B n) (z : Table X B N) => H (a.patch η z)
  have he := hs D κ h (by omega : m+16 ≤ n) ho G J (fun _ => hf _) hG
    (fun _ _ => hh _) (fun η => a.reads η H)
  rw [← a.integral D ν h F g hH]
  have ht : 2*(m:ℝ) ≤ n := by exact_mod_cast hmn
  calc
    _ ≤ C * (1+(n:ℝ))^2 * exp (-(c*((n:ℝ)-m))) := he
    _ ≤ C * ((1+(n:ℝ))^2 * exp (-(c/2*n))) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (by positivity)) hC.le
      nlinarith only [ht,hc]
    _ ≤ C * (E * exp (-(c/2/2*n))) := mul_le_mul_of_nonneg_left (hd n (Nat.cast_nonneg _)) hC.le
    _ = _ := (mul_assoc ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end

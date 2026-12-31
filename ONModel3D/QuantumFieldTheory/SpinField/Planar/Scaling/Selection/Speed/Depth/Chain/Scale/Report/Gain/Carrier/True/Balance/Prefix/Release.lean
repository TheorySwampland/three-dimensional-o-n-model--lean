module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Padding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Remove the independent padding in the local separation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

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

theorem padJoint (D : Sensor X 0 L) (κ : Site → Level X B) (ν : ProbabilityMeasure Ω)
    (x : Word X N) (y : Word B N) :
    Ladder.joint D κ ν (weave x y) = (field ν D (box N)).mass x * padMass κ x y := by
  simp only [Ladder.joint,Ladder.cellLaw,weave,prod_mul_distrib,integral_mul_const]
  rfl

theorem Padding.integral (a : Padding b κ) (D : Sensor X 0 L) (ν : ProbabilityMeasure Ω)
    (h : box n ⊆ box N) (F : Word X N → ℝ) (g : Word B n → ℝ)
    {H : Word X N → ℝ} (hH : Edge b n H) :
    (∑ z : Table X B N, Ladder.joint D κ ν z *
      ((F (Prod.fst ∘ z) - g (Ladder.report h z)) * H (a.patch (Ladder.report h z) z))) =
      (field ν D (box N)).mean (fun x => (F x - padGuess κ h g x) * H x) := by
  rw [← Equiv.sum_comp (unpair (box N) X B).symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  change (∑ y : Word B N, Ladder.joint D κ ν (weave x y) *
    ((F x - g (project h y)) * H (a.patch (project h y) (weave x y)))) =
    (field ν D (box N)).mass x * ((F x - padGuess κ h g x) * H x)
  simp only [padJoint,mul_assoc,← mul_sum]
  refine congrArg (_ * ·) ?_
  calc
    _ = ∑ y, (padMass κ x y * F x - padMass κ x y * g (project h y)) * H x := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : padMass κ x y = 0
      · simp [hy]
      rw [a.edge hH h x y hy,← mul_sub,mul_assoc]
    _ = _ := by rw [← sum_mul,sum_sub_distrib,← sum_mul,padMass_total,one_mul]; rfl

open Real (exp)

theorem barrier (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {X A B : Type} [Fintype X] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      {m n N L : ℕ} {D : Sensor X 0 L} {κ : Site → Level X B} {b : Site → X → A},
      Padding b κ → ∀ h : box n ⊆ box N, 2*m+32 ≤ n → (Ladder.through D κ).Small n (domain n) δ →
      Barrier (field ν D (box N)) b m h (C * exp (-(c*n))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,hs⟩ := Ladder.separation hν
  obtain ⟨E,hE,hd⟩ := power_decay 2 (half_pos hc)
  refine ⟨δ,C*E,c/2/2,hδ,by positivity,by positivity,?_⟩
  intro X A B _ _ _ _ m n N L D κ b a h hn ho F hf hF
  let G : Table X B N → ℝ := fun z => F (Prod.fst ∘ z)
  have hG : ReadsOn (fun i : ↥(box N) => i.val ∈ (box m : Set Site)) G :=
    fun _ _ e => hF _ _ fun i hi => congrArg Prod.fst (e i hi)
  let g : Word B n → ℝ := Ladder.guess D κ ν G
  refine ⟨padGuess κ h g,a.sees h g,fun H hh hH => ?_⟩
  let J := fun (η : Word B n) (z : Table X B N) => H (a.patch η z)
  have he := hs D κ h (by omega : m+16 ≤ n) ho G J (fun _ => hf _) hG
    (fun _ _ => hh _) (fun η => a.reads η H)
  rw [← a.integral D ν h F g hH]
  have ht : 2*(m:ℝ) ≤ n := by exact_mod_cast (show 2*m ≤ n by omega)
  calc
    _ ≤ C * (1+(n:ℝ))^2 * exp (-(c*((n:ℝ)-m))) := he
    _ ≤ C * ((1+(n:ℝ))^2 * exp (-(c/2*n))) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (by positivity)) hC.le
      nlinarith only [ht,hc]
    _ ≤ C * (E * exp (-(c/2/2*n))) := mul_le_mul_of_nonneg_left (hd n (Nat.cast_nonneg _)) hC.le
    _ = _ := (mul_assoc ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end

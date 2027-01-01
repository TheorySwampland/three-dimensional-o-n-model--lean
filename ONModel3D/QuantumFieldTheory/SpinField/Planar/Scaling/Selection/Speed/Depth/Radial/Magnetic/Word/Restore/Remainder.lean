module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Endpoint
import Mathlib.Tactic.Ring

/-! Average a function of all other outputs and their field readings. Disjoint input cylinders give the exact product with the selected branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Reference Finset MeasureTheory
open Survey (Index Record Other Remaining Output Beyond sites legRegion draw singleDraw
  device remainingLaw external farther selected outcome)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Fixed.Gap.Report (Test)
open UniqueCFT.Report (Law)
open UniqueCFT.Observation (finiteLaw integral_finiteLaw)
open Meet.Mixing.Private (observe)
open scoped Classical ProbabilityTheory

variable {A Ω : Type} [Fintype A] [MeasurableSpace Ω] {m : ℕ}
    {K : Channel (width m) A} (Y : Signal.Mark → ℕ × Finset Site)
    (w : List Signal.Mark) (i : Index w) (U : Sensor Ω A)
    (μ : ProbabilityMeasure Ω) (f : Index w → Ω → ℝ)
local notation "R" => Record Y w A
local notation "B" => Beyond Y w A i
local notation "Z" => Y (w.get i)
local notation "J" => outcome K Y w U μ
local notation "O" => external (A := A) Y w i f
local notation "S" => selected (A := A) (Ω := Ω) Y w i

variable (hc : Meet.Mixing.Interior K)
    (hd : ∀ j, j ≠ i → Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j)))
local notation "Q" => fun ω => branch hc (Z).2 (Z).1 (U.read ω)

def leftover (K : Channel (width m) A) (G : B → ℝ) (x : Ω) :=
  (remainingLaw K Y w U i x).mean (fun v => G (farther w i f x,v))

theorem leftover_bound {G : B → ℝ} (hG : UnitTest G) : UnitTest (leftover Y w i U f K G) :=
  fun _ => Law.abs_mean_bound _ fun _ => hG _

include hd in
theorem device_split (G : B → ℝ) (x : Ω) (H : Output Y w A i → ℝ) :
    (device K Y w U x).mean (fun o => G ((O) (x,o)) * H (o i)) =
      leftover Y w i U f K G x * ((Q) x).mean H := by
  let e := Survey.remainder (A := A) Y w i
  have he (v : Output Y w A i × Remaining Y w A i) :
      e.symm v i = v.1 ∧ (fun j : Other w i => e.symm v j.val) = v.2 :=
    ⟨congrArg Prod.fst (e.apply_symm_apply v),congrArg Prod.snd (e.apply_symm_apply v)⟩
  simp only [Law.mean,leftover]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [Survey.factor K Y w U i hd,single_branch Y w i U hc]
  have hr : (Survey.remainder Y w i (e.symm (z,v))).2 = v :=
    congrArg Prod.snd (e.apply_symm_apply (z,v))
  simp only [external,hr,(he (z,v)).1,(he (z,v)).2]
  ring

include hd in
theorem device_weight (G : B → ℝ) (x : Ω) (a : ℝ) (H : Output Y w A i → ℝ) :
    (device K Y w U x).mean (fun o => G ((O) (x,o)) * (a * H (o i))) =
      leftover Y w i U f K G x * (a * ((Q) x).mean H) := by
  rw [← mul_left_comm a (leftover Y w i U f K G x),← device_split Y w i U f hc hd,
    ← Law.mean_const_mul]
  exact congrArg (device K Y w U x).mean (funext fun _ => mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end

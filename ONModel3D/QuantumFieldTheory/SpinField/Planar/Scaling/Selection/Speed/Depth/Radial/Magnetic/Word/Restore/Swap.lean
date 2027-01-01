module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Forecast
import Mathlib.Tactic.Ring

/-! An inner test is replaced first, then the exterior one. Both estimates hold with any bounded multiplier on the complete parent pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Critical Reference
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window window_iff)
open Carrier (inside splice discrepancy border)
open Meet.Reading (project)
open Meet.Mixing (mean)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical
open Joining.Passage.Prediction (apply apply_bound mean_bound Accurate Probe sample replace)
open Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch)

variable {A C Y : Type} [Fintype A] [Fintype C]
    {V I O W T : Finset Site} {E D : ℝ}
    {p : Law (LettersOn A V)} {K : A → Law C}
    {R S : Kernel (LettersOn C V) (LettersOn A V)}

def parent (R : Kernel (LettersOn C V) (LettersOn A V)) (f : LettersOn A V → ℝ)
    (y : LettersOn C V) := apply R y f

omit [Fintype C] in
theorem parent_local (h : Local W R.mass) (f : LettersOn A V → ℝ) :
    Local W (parent R f) := by
  intro x y he
  simp only [parent,apply,h x y he]

omit [Fintype C] in
theorem parent_unit (R : Kernel (LettersOn C V) (LettersOn A V))
    {f : LettersOn A V → ℝ} (h : UnitTest f) : UnitTest (parent R f) :=
  fun y => apply_bound R y h

variable {f g : LettersOn A V → ℝ} {u : LettersOn C V → ℝ}

theorem inner_swap (ha : Accurate p K R I O E)
    (hF : Local I f) (hf : UnitTest f) (hG : Local O g) (hg : UnitTest g)
    (hu : UnitTest u) :
    |p.mean (fun x => g x * (f x * (batch K x).mean u)) -
      p.mean (fun x => g x * (batch K x).mean (fun y => parent R f y * u y))| ≤ E := by
  let G : Probe A C V := fun z x y => g x * (f z * u y)
  have he := ha G ⟨fun _ _ x y h => by simp only [G,hF x y h],
    fun _ _ x y h => by simp only [G,hG x y h],?_⟩
  · have h₁ : sample p K G = p.mean (fun x => g x * (f x * (batch K x).mean u)) := by
      refine congrArg p.mean (funext fun x => ?_)
      simp only [G,Law.mean,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have h₂ : replace p K R G =
        p.mean (fun x => g x * (batch K x).mean (fun y => parent R f y * u y)) := by
      refine congrArg p.mean (funext fun x => ?_)
      simp only [G,parent,Law.mean,apply,mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rwa [h₁,h₂] at he
  intro z x y
  simp only [G,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (hu y)).trans (hf z))).trans (hg x)

theorem outer_swap (ha : Accurate p K S O ∅ E)
    (hG : Local O g) (hg : UnitTest g) (hu : UnitTest u) :
    |p.mean (fun x => g x * (batch K x).mean u) -
      (p.bind (batch K)).mean (fun y => parent S g y * u y)| ≤ E := by
  let G : Probe A C V := fun z _ y => g z * u y
  have he := ha G ⟨fun _ _ x y h => by simp only [G,hG x y h],
    fun _ _ _ _ _ => rfl,?_⟩
  · have h₁ : sample p K G = p.mean (fun x => g x * (batch K x).mean u) := by
      refine congrArg p.mean (funext fun x => ?_)
      simp only [G,Law.mean,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have h₂ : replace p K S G =
        (p.bind (batch K)).mean (fun y => parent S g y * u y) := by
      rw [Law.bind_mean]
      refine congrArg p.mean (funext fun x => congrArg (batch K x).mean (funext fun y => ?_))
      simp only [G,parent,apply,sum_mul,mul_assoc]
    rwa [h₁,h₂] at he
  intro z x y
  simp only [G,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hu y)).trans (hg z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end

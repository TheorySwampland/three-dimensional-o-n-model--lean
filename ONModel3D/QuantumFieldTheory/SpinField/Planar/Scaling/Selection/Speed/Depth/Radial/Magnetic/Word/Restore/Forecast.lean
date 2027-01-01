module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Crown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Route

/-! A bounded predictor may be tested against both an arbitrary exterior test and an arbitrary test of the final report. -/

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

def UnitTest {X : Type} (f : X → ℝ) := ∀ x, |f x| ≤ 1

theorem UnitTest.mul {X : Type} {f g : X → ℝ} (hf : UnitTest f) (hg : UnitTest g) :
    UnitTest (fun x => f x * g x) := by
  intro x
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg x)).trans (hf x)

abbrev Report (X Y : Type) := (Y → ℝ) → X → ℝ

def Contracts {X : Type} (M : Report X Y) := ∀ h, UnitTest h → UnitTest (M h)

def Forecast (p : Law (LettersOn A V)) (M : Report (LettersOn A V) Y)
    (I O : Finset Site) (E : ℝ) :=
  ∀ f : LettersOn A V → ℝ, Local I f → UnitTest f →
    ∃ r : Y → ℝ, UnitTest r ∧
      ∀ g : LettersOn A V → ℝ, Local O g → UnitTest g →
        ∀ h : Y → ℝ, UnitTest h →
          |p.mean (fun x => g x * (f x * M h x)) -
            p.mean (fun x => g x * M (fun y => r y * h y) x)| ≤ E

variable {M : Report (LettersOn A V) Y}

omit [Fintype C] in
theorem Forecast.weaken (h : Forecast p M I O E) (he : E ≤ D) :
    Forecast p M I O D := by
  intro f hF hf
  obtain ⟨r,hr,hr'⟩ := h f hF hf
  exact ⟨r,hr,fun g hG hg h hh => (hr' g hG hg h hh).trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover a signed field observation without enlarging the prescribed set of fine letters. Affine normalization is clipped only on a null exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Filter Reference MeasureTheory
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local fill fill_apply)
open Joining.Division (Space Coupled letters measurable_letters Covers Close Moments)
open Recovery.Strong.Magnetic (info info_le)
open QFTInfra.Foundation (Point)
open Meet.Mixing.Private (observe array)
open Meet.Mixing (mean)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {p : Letters A}
    {ρ : Measure (Space A)} [IsProbabilityMeasure ρ] {X Z : Field 2 → ℝ}
    {V I O : Finset Site} {n : ℕ} {ε δ : ℝ}

open Recovery.Relay.Label (clip clip_nonneg clip_le_one measurable_clip clip_eq)

def approximates (ρ : Measure (Space A)) (n : ℕ) (X : Field 2 → ℝ)
    (f : LettersOn A V → ℝ) (ε : ℝ) :=
  Close ρ n X (fun x => f (V.restrict x)) ε

variable [Nonempty A] {B : Set (Point 2)}

theorem approximate (hρ : Coupled μ U ρ) (hr : Joining.Division.Restores μ U)
    (hm : Moments μ) (hX : Measurable[info B] X) (hx : ∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ 1)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ I V : Finset Site, (∀ i, Joining.Division.center n i ∈ B → i ∈ I) →
      I ⊆ V → ∃ f : LettersOn A V → ℝ, Local I f ∧ UnitTest f ∧ approximates ρ n X f ε := by
  let L (n : ℕ) := Joining.Division.center n ⁻¹' B
  have hc : Covers L B := fun _ _ h => .of_forall fun _ _ hi => h hi
  let P := fun ω => clip ((X ω+1)/2)
  have hp : Measurable[info B] P :=
    measurable_clip.comp ((hX.add measurable_const).div_const _)
  have hv := Joining.Division.restore hρ hr hm hc hp (fun _ => ⟨clip_nonneg _,clip_le_one _⟩)
  filter_upwards [hv _ (half_pos he)] with n hn
  intro I V hi hV
  obtain ⟨T,g,hT,hg,hg'⟩ := hn
  have ht : T ⊆ I := fun i h => hi i (hT h)
  let f := fun x : LettersOn A V => 2*g (fill x) - 1
  refine ⟨f,?_,?_,?_⟩
  · intro x y hxy
    have h : g (fill x) = g (fill y) := hg.support fun i h => by
      rw [fill_apply _ (hV (ht h)),fill_apply _ (hV (ht h))]
      exact hxy _ (ht h)
    simp only [f,h]
  · intro x
    simp only [f,abs_le]
    constructor <;> linarith only [hg.pos (fill x),hg.unit (fill x)]
  have h₁ (x : Site → A) : f (V.restrict x) = 2*g x - 1 := by
    have h : g (fill (V.restrict x)) = g x :=
      hg.support fun _ hi' => fill_apply _ (hV (ht hi'))
    simp only [f,h]
  have h₂ : (∫ p, |X p.1 - f (V.restrict (letters n p))| ∂ρ) =
      2 * ∫ p, |P p.1 - g (letters n p)| ∂ρ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hρ.field.quasiMeasurePreserving.ae hx] with p hy
    change |X p.1| ≤ 1 at hy
    rw [abs_le] at hy
    have hh : P p.1 = (X p.1+1)/2 := clip_eq (by linarith) (by linarith)
    rw [h₁,hh,show X p.1-(2*g (letters n p)-1) =
      2*((X p.1+1)/2-g (letters n p)) by ring,abs_mul,abs_of_pos zero_lt_two]
  exact h₂.trans_le ((mul_le_mul_of_nonneg_left hg' zero_le_two).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end

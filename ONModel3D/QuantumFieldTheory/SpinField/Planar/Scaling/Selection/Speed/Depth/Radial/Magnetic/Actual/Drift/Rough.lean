module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Panel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coarse prices for the error in comparing two posterior
readings. This price is used only with the spatial tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

variable {l : Filter ℕ} {L R S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    {V W : ∀ s, ℕ → Reverse.Row A (S s)} {a : ℕ → ℝ}

open MeasureTheory NonGaussian
open Meet.Reading (positive)
open Update.Dual (Priced reading)
open Update.Ring (input input_two input_le span)
open Update (Layers posterior)
open Integrability (Strong tariff tariff_nonneg budget_le rough_le)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Jet (Panel Tame following)

variable {X : Type} [NormedAddCommGroup X] {κ η : ℝ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hν : IsFreeBoundaryState betaChi ν} {U : Panel A X S}
    {x : ℕ → X} {Z : ℕ → ℕ → Letters A}


def Rough (l : Filter ℕ) (L R : ℕ → ℕ) (q : ℕ → ℕ → Letters A)
    (V : ∀ s, ℕ → Reverse.Row A (S s)) : Prop :=
  ∃ k a : ℕ, 2 ≤ k ∧ ∀ B : ℕ, ∀ᶠ s in l, ∀ i, Near B (L s) (R s) i →
    Update.Dual.Priced (q s i) k a (gain 1 (L s)) (V s i)

theorem Rough.of_tame (hw : Frame l L R S q hκ hc hν η)
    (h : Tame l R q Z U) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) :
    Rough l L R Z (fun s i => (U s (x s) i).2) := by
  obtain ⟨k,d,hk,h⟩ := h
  obtain ⟨_,_,h⟩ := h 2 le_rfl
  refine ⟨k,d,hk,fun B => ?_⟩
  obtain ⟨γ,hγ,he⟩ := tilt B one_pos
  obtain ⟨C,hC,h⟩ := h γ hγ
  filter_upwards [h,hx,hw.time B,hw.top.eventually (he C hC.le)] with s hs hx ht he i hi
  have hr := (hs _ hx i (ht i hi)).row
  exact (hr.mono (mul_pos hC (Meet.Green.discount_pos ..)).le le_rfl le_rfl (he _ _ hi)).bound

theorem Rough.scale (h : Rough l L R q V) (ha : ∀ᶠ s in l, |a s| ≤ 1) :
    Rough l L R q (fun s i => a s • V s i) := by
  obtain ⟨k,d,hk,h⟩ := h
  refine ⟨k,d,hk,fun B => ?_⟩
  filter_upwards [h B,ha] with s hs ha i hi n hn f
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hs _ hi n hn f)

theorem Rough.average (hp : ∀ s i U x, 0 < entries (q s i) U x) :
    Rough l L R q (S := S) (fun s i => Update.average (hp s i) (S s)) := by
  refine ⟨2,0,le_rfl,fun _ => .of_forall fun s i _ n hn f => ?_⟩
  refine (Update.Power.average_priced (hp s i) (S s) two_pos n hn f).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (gain_one zero_le_one _)
    (by positivity)) (normAt_nonneg ..)

theorem rough_bound (m d M : ℕ) (hD : 0 < D) :
    Update.Ring.rough m d M D ≤ tariff m d * (1+(M:ℝ))^(3*d)*D^d := by
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
    ((rough_le m d M).trans (budget_le m d M)) (pow_pos hD _).le)
  unfold Update.Ring.rough
  rw [mul_assoc (Update.Fibre.price d),← mul_pow]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end

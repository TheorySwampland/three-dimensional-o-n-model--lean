module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical comparison supplies the same translation and
temporal estimates after passing to any of its moving sections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Offset (Frame Near gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u J D b h : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono Cost)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable {r M N o : ℕ} {P Q : Letters A} {F : Reverse.Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Reverse.Row A N} {C : ℝ} {i : ℕ}

structure Supply (l : Filter ℕ) (L R S : ℕ → ℕ) (q : ℕ → ℕ → Letters A)
    (hκ : 0 < κ) (hc : Meet.Mixing.Interior K) (hν : IsFreeBoundaryState betaChi ν) (η : ℝ) :
    Prop extends Frame l L R S q hκ hc hν η where
  outside : (0:Site) ∉ K.cell
  windows : ∃ ε : ℝ, ε ≤ (Reverse.charge hν).choose ∧ ε ≤ (Reverse.space hν).choose ∧
    Interior.Windows l ν hc q κ ε (Reverse.charge hν).choose_spec.2.choose R

theorem fits {u₀ : ℕ → ℕ} (hw : Frame l L R S q hκ hc hν η)
    (hf : Bound (fun s => (u₀ s:ℝ))) :
    ∀ᶠ s in l, u₀ (L s) ≤ S s := by
  obtain ⟨c,h⟩ := (Bound.const zero_le_one).add hf
  filter_upwards [hw.large,hw.top.eventually h,(hw.room.const_mul_left c).bound one_pos]
    with s hs ht hr
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hr
  have he : gain c (L s) ≤ exp (2*R s) :=
    Real.exp_le_exp.mpr (by linarith only [(le_abs_self _).trans hr,Nat.cast_nonneg (α := ℝ) (R s)])
  exact (Nat.cast_le (α := ℝ)).mp (le_of_add_le_add_left (ht.2.trans (he.trans hs)))

theorem same (hw : Frame l L R S q hκ hc hν η) (B : ℕ) :
    ∀ᶠ s in l, 2*limit B (L s) ≤ S s := by
  refine fits (u₀ := fun L => 2*limit B L) hw ?_
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact (Bound.const (by norm_num)).mul (Bound.radius B)

theorem local_size {n : ℕ} (hn : n ≤ limit B r) :
    Translate.size m d (limit B r) n ≤ Translate.size m d (limit B r) (limit B r) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _)

theorem margin (d B : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n ≤ limit B L, ∀ M ≥ limit (B+1) L,
      n ≤ M ∧ Translate.Margin d n M := by
  filter_upwards [scale_up B (span d+35)] with L hl n hn M hM
  have h₀ := limit_one B L
  have h₁ := Nat.mul_le_mul_left (span d) hn
  rw [add_mul] at hl
  exact ⟨by omega,by omega,fun _ => by omega⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end

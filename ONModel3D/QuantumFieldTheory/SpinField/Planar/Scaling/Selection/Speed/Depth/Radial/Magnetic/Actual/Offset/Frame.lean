module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the common realized series at each moving center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

structure Frame (l : Filter ℕ) (L R S : ℕ → ℕ) (q : ℕ → ℕ → Letters A)
    (hκ : 0 < κ) (hc : Meet.Mixing.Interior K) (hν : IsFreeBoundaryState betaChi ν) (η : ℝ) :
    Prop where
  top : Tendsto L l atTop
  room : (fun s => (L s:ℝ)) =o[l] fun s => (R s:ℝ)
  large : ∀ᶠ s in l, exp (2*R s) ≤ 1+(S s:ℝ)
  lower : ∀ s i, Lower (q s i) κ
  homogeneous : ∀ s i, Homogeneous (q s i)
  interior : 0 < m
  ring : Physical ν η
  step : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η ∧
    Step ν hc (q s i) (q s (i+1)) (display hν).choose

namespace Frame

variable {hν : IsFreeBoundaryState betaChi ν} (h : Frame l L R S q hκ hc hν η)
include h

theorem time (B : ℕ) :
    ∀ᶠ s in l, ∀ i, Near B (L s) (R s) i → i < 2*R s := by
  filter_upwards [h.top.eventually_ge_atTop 1,(h.room.const_mul_left ((B:ℝ)+1)).bound one_pos]
    with s hl hr i hi
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hr
  have he : B*L s < R s := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_mul]
    linarith only [(le_abs_self _).trans hr,(Nat.one_le_cast (α := ℝ)).mpr hl]
  unfold Near at hi
  omega

theorem capacity (d B : ℕ) : ∀ᶠ s in l, 2*extent m d B (L s) ≤ S s := by
  obtain ⟨b,_,hb⟩ := extent_bound m d B
  filter_upwards [h.large,h.top.eventually hb,(h.room.const_mul_left b).bound one_pos]
    with s hs hb hr
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hr
  have he : gain b (L s) ≤ exp (2*R s) :=
    Real.exp_le_exp.mpr (by linarith only [(le_abs_self _).trans hr,Nat.cast_nonneg (α := ℝ) (R s)])
  exact (Nat.cast_le (α := ℝ)).mp (le_of_add_le_add_left (hb.trans (he.trans hs)))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end

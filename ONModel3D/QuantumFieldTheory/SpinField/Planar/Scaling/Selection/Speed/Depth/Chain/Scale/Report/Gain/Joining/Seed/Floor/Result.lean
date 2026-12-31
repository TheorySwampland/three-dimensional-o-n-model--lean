module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor.Grouped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor.Pattern
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common microscopic report floor persists at the limit under
all bounded local tilts and arbitrary positive exterior factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor

open Finset MeasureTheory Filter Reference
open Meet.Reading (event measurable_event project)
open Recovery.Letter (Word)
open scoped Classical ENNReal symmDiff

open Recovery.Layer.Band.Tree (group grouped grouped_mass)
open Angle (flat tilt)
open Real (exp)
open Stress.Fixed (IsBoundedObservable)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m R u L : ℕ} {κ : ℝ} {v : Site}

section

variable {X : Type} [MeasurableSpace X] {e : Experiment (Word A m) X} (b : Tilt.Field e v R u L)

theorem robust (hκ : 0 < κ) (hb : κ ≤ b.κ)
    (hw : ∀ i ∈ box R, ∀ a, exp (b.W i a) ∈ Set.Icc (1/2:ℝ) (3/2)) :
    Robust (e.law v R) (floor κ m) := by
  intro i a a' x
  by_cases hi : i ∈ box R
  · let f (z : Word (Word A m) R) (σ : Ω) := b.G σ * exp (tilt b.W R z) * b.P.weight (flat z) σ
    have hu (z : Word (Word A m) R) : Integrable (f z) b.ν.toMeasure := by
      have ht := b.P.weight_test (flat z)
      have hc : IsBoundedObservable (fun _ : Ω => exp (tilt b.W R z)) :=
        ⟨measurable_const,_,fun _ => le_rfl⟩
      exact ((b.bounded.mul hc).mul ⟨ht.1,1,ht.2⟩).integrable _
    rw [b.mass,b.mass,← integral_const_mul]
    refine integral_mono ((hu _).const_mul _) (hu _) fun σ => ?_
    have hg := mul_le_mul_of_nonneg_left (weight_compare b hκ hb hw σ ⟨i,hi⟩ a a' x) (b.nonneg σ)
    simpa only [f,mul_assoc,mul_comm,mul_left_comm] using hg
  have he : swap i a a' x = x := funext fun j =>
    ite_eq_right (show j.val ≠ i from fun h => hi (h ▸ j.property))
  have hk : floor κ m ≤ 1 := by
    have ht := pow_le_one₀ hκ.le (hb.trans b.reported.one) (n := (box m).card)
    unfold floor
    linarith only [ht]
  rw [he]
  exact mul_le_of_le_one_left (b.positive x).le hk

end

def constant (A : Type) [Fintype A] (m : ℕ) (κ : ℝ) :=
  floor κ m / (Fintype.card (Word A m) : ℝ)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem constant_pos (hκ : 0 < κ) (m : ℕ) : 0 < constant A m κ :=
  div_pos (floor_pos hκ m) (by positivity)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    {e : ∀ i, Experiment (Word A m) (X i)} {p : Letters (Word A m)}

theorem lower (hq : Arrives l (fun i => (e i).law) p) (hκ : 0 < κ)
    (h : ∀ᶠ R : ℕ in atTop, ∀ᶠ i in l,
      ∃ u L, ∃ b : Tilt.Field (e i) 0 R u L, κ ≤ b.κ ∧
        ∀ j ∈ box R, ∀ a, exp (b.W j a) ∈ Set.Icc (1/2:ℝ) (3/2)) :
    Lower p (constant A m κ) := by
  apply Protected.lower _ (floor_pos hκ m).le
  refine transferred hq ?_
  filter_upwards [h] with R hR
  filter_upwards [hR] with i hi
  obtain ⟨u,L,b,hb,hw⟩ := hi
  exact robust b hκ hb hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor
end

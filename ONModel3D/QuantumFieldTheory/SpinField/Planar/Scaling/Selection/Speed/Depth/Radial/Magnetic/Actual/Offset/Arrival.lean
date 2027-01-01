module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Start
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the errors of at most a fixed multiple of the logarithmic
depth without changing the requested growth class. -/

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

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable [Nonempty A] {r M N o : ℕ} {P Q : Letters A} {F : Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Row A N} {C : ℝ} {i : ℕ}

omit [Nonempty A] in
theorem Start.mono (h : Start q₀ Y k t u B o r C) {b : ℕ}
    (hk : k ≤ j) (hu : u ≤ b) (hc : C ≤ E) : Start q₀ Y j t b B o r E := by
  intro i hi n hn v hv h' f z T hz hf
  exact (h i hi n hn v hv h' f hz (hf.mono hk hu)).trans
    (mul_le_mul_of_nonneg_right hc hf.scale)

theorem walk_price (B : ℕ) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ((((B*L:ℕ):ℝ)+1)*(2*gain (δ/2) L)) ≤ gain δ L := by
  filter_upwards [charge 1 1 (2*((B:ℝ)+1)) (by positivity) (half_lt_self hδ)] with L h
  refine le_trans ?_ (h L (room_base le_rfl le_rfl))
  rw [pow_one,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (gain_pos ..).le
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) L]

omit [Nonempty A] in
theorem conclude (hl : Tendsto L l atTop)
    (h : ∃ u : ℕ, ∀ t : ℕ, ∃ k : ℕ, 2 ≤ k ∧ ∀ B : ℕ, ∀ ε > (0:ℝ),
      ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      Start (q s) (V s x) k t u B (L s) (R s) (2*gain ε (L s)) ∧
      Hop (q s) (V s x) m k t u B (L s) (R s) (2*gain ε (L s))) :
    Family l L R q V := by
  obtain ⟨u,h⟩ := h
  refine ⟨u,fun t => ?_⟩
  obtain ⟨k,hk,h⟩ := h t
  refine ⟨k,hk,fun B δ hδ => ?_⟩
  filter_upwards [h B _ (half_pos hδ),hl.eventually (walk_price B hδ),
    hl.eventually_ge_atTop (m+34),hl.eventually_ge_atTop B] with s hs hp hm hb x hx i hi
  exact (walk (hs x hx).1 (hs x hx).2 hm hb hi).mono le_rfl le_rfl le_rfl hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single large panel suffices for the whole prediction
chain. The smaller panel used for a nonlinear contribution
does not depend on the length of that chain. -/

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

def wide (b B D : ℕ) := max (B+2) (max D (b*D+1))

structure Chart (b B D L S : ℕ) : Prop where
  cover : 2*limit (wide b B D) L ≤ S
  ample : D*L ≤ limit (B+1) L
  square : L^2 ≤ limit (B+1) L
  radius : 2*limit B L ≤ limit (B+1) L
  depth : 4 ≤ limit (B+1) L
  span : limit (B+1) L + 34 ≤ limit (wide b B D) L
  shift : ∀ t ≤ D*L, ∀ v ∈ box B, b^t • v ∈ box (limit (wide b B D) L)
  price : ∀ t ≤ D*L, exp t ≤ 1+(limit (wide b B D) L:ℝ)

theorem chart (hw : Frame l L R S q hκ hc hν η) (b B D : ℕ) :
    ∀ᶠ s in l, Chart b B D (L s) (S s) := by
  let J := wide b B D
  have hh : B+2 ≤ J := le_max_left ..
  have hd : D ≤ J := (le_max_left ..).trans (le_max_right ..)
  have hu : b*D+1 ≤ J := (le_max_right ..).trans (le_max_right ..)
  filter_upwards [same hw J,hw.top.eventually (square B),hw.top.eventually (scale_up B 2),
    hw.top.eventually (margin 0 (B+1)),hw.top.eventually (stretch b B D),
    hw.top.eventually_ge_atTop (D+2)] with s hS h₂ hr hm ht hl
  have h₁ := limit_mono hh (L s)
  refine ⟨hS,le_trans ?_ h₂,h₂,hr,le_trans ?_ h₂,(hm _ le_rfl _ h₁).2.1,
    fun t hs v hv => box_subset (limit_mono hu _) (ht _ hs _ hv),fun t hs => ?_⟩
  · rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  · nlinarith only [hl,Nat.zero_le D]
  have he : t ≤ J*L s := hs.trans (Nat.mul_le_mul_right _ hd)
  refine le_trans (Real.exp_le_exp.mpr (show (t:ℝ) ≤ J*(L s:ℝ) by exact_mod_cast he)) ?_
  rw [add_comm 1]
  exact (Nat.lt_floor_add_one _).le

namespace Chart

variable {s : ℕ}

theorem fit (h : Chart b B D o s) : limit (wide b B D) o ≤ s := by have := h.cover; omega

theorem place (h : Chart b B D o s) (ht : t ≤ D*o) (hv : v ∈ box B) :
    τ (b^t • v) (box (limit (wide b B D) o)) ⊆ box s :=
  move_inside (h.shift _ ht _ hv) (by have := h.cover; omega)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end

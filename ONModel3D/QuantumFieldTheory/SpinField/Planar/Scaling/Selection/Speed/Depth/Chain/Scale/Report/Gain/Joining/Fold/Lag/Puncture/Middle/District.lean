module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All original exterior gate inputs are disjoint from the new district, and all final gates miss the requested insertion zone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Survey (Index shell thickness district)
open Relay.Positive (Range)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j r : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {a : Signal.Mark} {σ W : ℝ} {c : Site}
    {i b : Index p}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "b₀" => (width m:ℝ)
local notation "g₁" => max g 16


def only (a : Signal.Mark) : Index [a] := ⟨0,by simp⟩

theorem reduced_distant (hc : (a.2.1:ℝ)*exp (-σ*W) ≤ ‖c-a.1‖) :
    distant g₁ c (reduced σ W a) := by
  have h : ((reduced σ W a).2.1:ℝ) ≤ ‖c-a.1‖ :=
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).trans hc
  exact mul_le_mul (by exact_mod_cast (by omega : 3 ≤ g₁)) h
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem inside_zone (h : Expense.Record K g j p) (hd : distant g c (p.get i))
    (hr : 4*(r:ℝ) ≤ ‖c-(p.get i).1‖) :
    (Entry.support K (Y₀ (p.get i)) : Set Site) ⊆
      (StatisticalMechanics.move c (box r) : Set Site)ᶜ := by
  intro x hx hxc
  have h₁ := Survey.input_distance h.interior h.positive h.parcel.gaps.2.1
    (h.parcel.gaps.2.2.2 i).1 hx h.base
  have h₂ := norm_sub_le_norm_sub_add_norm_sub c x (p.get i).1
  rw [norm_sub_rev c x] at h₂
  have h₃ : ‖x-c‖ ≤ r := (mem_move_box ..).mp hxc
  have h₄ : 3 * ‖c-(p.get i).1‖ ≤ 4 * ‖x-(p.get i).1‖ := by
    linarith only [h₂,h₃,hr]
  have h₅ : 0 < ((p.get i).2.1:ℝ) := (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)).trans_lt (small_charge h i)
  unfold distant at hd
  linarith only [h₁,hd,h₅,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) g)]

theorem apart (h : Expense.Record K g j p) (hb : b ≠ i)
    (hσ : 0 < σ) (hw : 0 ≤ W) {x : Site}
    (hx : x ∈ Entry.support K (Y₀ (p.get b)))
    (hy : ((max g 16 : ℕ):ℝ)*‖x-(p.get i).1‖ ≤ 2*(reduced σ W (p.get i)).2.1) : False := by
  have ht := Survey.input_distance h.interior h.positive h.parcel.gaps.2.1
    (h.parcel.gaps.2.2.2 b).1 hx h.base
  have hu : (g:ℝ)*‖x-(p.get i).1‖ ≤ 2*(p.get i).2.1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left g 16)) (norm_nonneg _)).trans
      (hy.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (reduced_le hσ hw _)) zero_le_two))
  have hv := norm_sub_le_norm_sub_add_norm_sub (p.get b).1 x (p.get i).1
  rw [norm_sub_rev _ x] at hv
  linarith only [ht,hu,h.parcel.gaps.2.2.1 b i hb,Nat.cast_nonneg (α := ℝ) (p.get b).2.1,
    Nat.cast_nonneg (α := ℝ) (p.get i).2.1,
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) g)]

variable (h : Expense.Record K g j p) (hσ : 0 < σ) (hw : 0 ≤ W)
    (ht : Expense.Record K (max g 16) j [reduced σ W (p.get i)])
local notation "v₀" => reduced σ W (p.get i)

include h hσ hw ht

theorem other_ring (hb : b ≠ i) :
    Disjoint (Entry.support K (Y₀ (p.get b))) (Entry.support K (ring m g j σ W (p.get i))) :=
  disjoint_left.mpr fun _ hx hy => apart (i := i) h hb hσ hw hx
    (Survey.input_distance ht.interior ht.positive ht.parcel.gaps.2.1
      (ht.parcel.gaps.2.2.2 (only v₀)).1 hy ht.base)

theorem other_district (hb : b ≠ i) :
    Disjoint (Entry.support K (Y₀ (p.get b))) (district m g₁ H₀ v₀ H₀) :=
  disjoint_left.mpr fun _ hx hy => apart (i := i) h hb hσ hw hx
    (Survey.district_distance ht.base ht.positive ht.parcel.gaps.2.1
      (ht.parcel.gaps.2.2.2 (only v₀)).1 hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end

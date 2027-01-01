module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Sight
import Mathlib.Tactic.Positivity

/-! Select a moving test whenever uniformity over the finite
translated observations fails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Chain.Scale.Report (layers gap)
open Residual (unitScale window_units unit_positive)
open Translate (place)
open Offset (room spread length gain)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Topology Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} {l : Filter ℕ} {a : ℕ → ℝ} {B : ℕ} {L M : ℕ → ℕ}
    {v : ℕ → Site} {f : ∀ s, Reverse.Test A (L s)}


def distance (a : ℕ → ℝ) (B s : ℕ) := ⌊Real.exp (B*window a s)⌋₊

theorem select (ha : PositiveScale l a) (B : ℕ)
    {P : ℕ → ℤ → ∀ n : ℕ, Site → Reverse.Test A n → Prop}
    (h : ∀ i : Position l a, ∀ {L : ℕ → ℕ} {v : ℕ → Site} {f : ∀ s, Reverse.Test A (L s)} {H : ℕ},
      Sight l a H L (fun s => distance a B s + L s) v f →
      ∀ᶠ s in l, P s (i.val s) (L s) (v s) (f s)) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      ∀ n : ℕ, (n:ℝ) ≤ window a s^B → ∀ v ∈ box (distance a B s),
      ∀ f : Reverse.Test A n, (∀ x, |f x| ≤ 1) → P s i n v f := by
  let Q (s : ℕ) (i : ℤ) (n : ℕ) (f : Reverse.Test A n) :=
    (i.natAbs:ℝ) ≤ B*window a s ∧ (n:ℝ) ≤ window a s^B ∧ ∀ x, |f x| ≤ 1
  have sel (s : ℕ) : ∃ (i : ℤ) (n : ℕ) (v : Site) (f : Reverse.Test A n),
      v ∈ box (distance a B s) ∧ (1 ≤ window a s → Q s i n f) ∧
      (P s i n v f → ∀ j r w g, w ∈ box (distance a B s) → Q s j r g → P s j r w g) := by
    by_cases bad : ∃ j r w g, w ∈ box (distance a B s) ∧ Q s j r g ∧ ¬ P s j r w g
    · obtain ⟨j,r,w,g,hw,hg,hb⟩ := bad
      exact ⟨j,r,w,g,hw,fun _ => hg,fun hp => (hb hp).elim⟩
    refine ⟨0,0,0,0,origin _,fun hw => ?_,fun _ j r w g hw hq =>
      Classical.byContradiction fun hh => bad ⟨j,r,w,g,hw,hq,hh⟩⟩
    have hw' := zero_le_one.trans hw
    exact ⟨by simpa using mul_nonneg (Nat.cast_nonneg B) hw',
      by simpa using pow_nonneg hw' B,fun _ => by simp⟩
  choose i N v f hs using sel
  have hu := ha.large.mono fun s h => (hs s).2.1 h
  let j : Position l a := ⟨i,B,Nat.cast_nonneg _,hu.mono fun _ h => h.1⟩
  obtain ⟨H,_,hb⟩ := Offset.bounds B
  have hh := (ha.large.and hu).mono fun s h => hb a s h.1 _ h.2.2.1
  have ht : Sight l a H N (fun s => distance a B s + N s) v f :=
    ⟨fun s => move_inside (hs s).1 le_rfl,fun _ => Nat.le_add_left ..,
      Taylor.slow_of_poly ha (D := B) (IsBigO.of_norm_eventuallyLE
        (hu.mono fun s h => by simpa only [Real.norm_natCast] using h.2.1)),
      hh.mono fun _ h => h.2.2,hh.mono fun _ h => h.1,
      hh.mono fun s h => Critical.Cut.box_subset h.2.1 (hs s).1,hu.mono fun _ h => h.2.2⟩
  filter_upwards [h j ht] with s he k hk R hr w hw g hg
  exact (hs s).2.2 he k R w g hw ⟨hk,hr,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end

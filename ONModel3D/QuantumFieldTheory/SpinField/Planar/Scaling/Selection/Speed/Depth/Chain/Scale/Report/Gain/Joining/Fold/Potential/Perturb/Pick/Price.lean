module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Representative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Store both row and field prices before extraction, allowing a fixed real coefficient at each sampling point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset Filter Reference
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (Rep)
open Actual.Reverse (Cost)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : I → Letters A} {hh : ∀ i, Homogeneous (q i)} {S : I → ℕ}
    {l : Filter I} {y : I → ℝ}
    {V W : ∀ i, Hilbert (q i)} {G H : ∀ i, Reverse.Row A (S i)}
    {k n d : ℕ}

def Price (l : Filter I) (y : I → ℝ) (hh : ∀ i, Homogeneous (q i))
    (S : I → ℕ) (n : ℕ) (V : ∀ i, Hilbert (q i)) (G : ∀ i, Reverse.Row A (S i)) : Prop :=
  (∃ j ≥ (2:ℕ), ∃ a : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ i in l, Cost (q i) j a (C*y i^n) (G i)) ∧
  ∀ k ≥ (2:ℕ), ∃ e > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ i in l,
    Rep (hh i) k e (C*y i^n) b (y i^(-(u:ℝ))) (V i)

theorem add_rep {p : Letters A} {h : Homogeneous p} {X Y : Hilbert p} {b e D E B C : ℝ}
    (hk : 1 ≤ k) (he : 0 < e) (hb : 0 < b)
    (hX : Rep h k e D b B X) (hY : Rep h k e E b C Y) :
    Rep h k e (D+E) b (B+C) (X+Y) := by
  obtain ⟨U,hU,hu⟩ := hX
  obtain ⟨W,hW,hw⟩ := hY
  refine ⟨U+W,Residual.sum_layers (by omega) hU hW,?_⟩
  rw [Residual.summed_add hk he hU hW,add_sub_add_comm]
  exact Shifts.add hb hk hu hw

theorem Price.zero (hy : PositiveScale l y) (hh : ∀ i, Homogeneous (q i)) (S : I → ℕ) (n : ℕ) :
    Price l y hh S n (fun _ => 0) (fun _ => 0) := by
  constructor
  · refine ⟨2,le_rfl,0,0,le_rfl,.of_forall fun i => ?_⟩
    refine ⟨rfl,fun N h f => ?_⟩
    simp
  intro k hk
  refine ⟨1,one_pos,1,one_pos,0,0,le_rfl,?_⟩
  filter_upwards [hy.pos] with i hi
  rw [zero_mul]
  have hz : summed (q i) 0 = 0 := by simpa only [zero_smul] using (summed_scale (p := q i) 0 0)
  refine ⟨0,zero_decays (by omega),?_⟩
  have ht := constant_shifts (d := 1) (hh i) (by omega : 1 ≤ 2*k) 0
  rw [zero_smul] at ht
  rw [hz,sub_zero]
  exact ht.mono le_rfl le_rfl (Real.rpow_nonneg hi.le _)

theorem Price.scale (h : Price l y hh S n V G) (hy : PositiveScale l y) (c : ℝ) :
    Price l y hh S n (fun i => c • V i) (fun i => c • G i) := by
  constructor
  · obtain ⟨j,hj,a,C,hC,hg⟩ := h.1
    refine ⟨j,hj,a,|c| * C,by positivity,hg.mono fun i hi => ?_⟩
    rw [mul_assoc]
    exact Update.Clip.scale_cost hi c
  intro k hk
  obtain ⟨e,he,b,hb,u,C,hC,hv⟩ := h.2 k hk
  refine ⟨e,he,b,hb,u+1,|c| * C,by positivity,?_⟩
  have ht : -((u+1:ℕ):ℝ) < -(u:ℝ) := neg_lt_neg (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  filter_upwards [hv,absorb hy ht |c|] with i hi hp
  rw [mul_assoc]
  exact (hi.scale c).mono le_rfl le_rfl le_rfl le_rfl hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end

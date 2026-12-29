module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Window

/-! A logarithmic comparison position and its predecessor remain
inside the same physical update window on both report trajectories. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report

open Asymptotics Filter Reference
open Meet (PositiveScale window)
open Meet.Trajectory (Position)
open Residue.Sheet (Point)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {u : Letters A} {b : ℕ} {K : Channel b A}
    {l : Filter ℕ} {a w : ℕ → ℝ} {p q : ℕ → ℤ → Letters A} {κ : ℝ}

theorem Track.previous_push (hp : Track l w K u p κ) (hw : PositiveScale l w)
    (hag : window a =O[l] window w) (i : Position l a) :
    ∀ᶠ s in l, K.push (p s (i.val s - 1)) = p s (i.val s) := by
  obtain ⟨D, hD, hi⟩ := i.size
  obtain ⟨C, _, hc⟩ := hag.exists_pos
  let L := D * C + 1
  filter_upwards [eventually_comap.mp (hp.push L), hi, hc.bound, hw.large] with s hs hi hc hw
  rw [Real.norm_of_nonneg (zero_le_one.trans hw)] at hc
  have hcmp : window a s ≤ C * window w s :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hc)
  have hj : (i.val s - 1).natAbs ≤ (i.val s).natAbs + 1 := by
    simpa only [Int.natAbs_one] using Int.natAbs_sub_le (i.val s) 1
  have ht : ((i.val s - 1).natAbs : ℝ) ≤ L * window w s := calc
    _ ≤ ((i.val s).natAbs : ℝ) + 1 := by exact_mod_cast hj
    _ ≤ D * window a s + 1 := add_le_add hi le_rfl
    _ ≤ D * (C * window w s) + window w s := add_le_add (mul_le_mul_of_nonneg_left hcmp hD) hw
    _ = _ := by
      unfold L
      rw [add_mul, one_mul, mul_assoc]
  simpa only [sub_add_cancel] using hs (⟨s, i.val s - 1, ht⟩ :
    Point (fun n => L * window w n)) rfl

variable [Nonempty A] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Meet.Reading.Tests A E} {D : Meet.Reading.Tests A F}
    {d r : ℕ → ℕ} {S : ℕ → Finset Site}

theorem taylor (hp : Track l w K u p κ) (hq : Track l w K u q κ)
    (ha : PositiveScale l a) (hw : PositiveScale l w) (hag : window a =O[l] window w)
    (P : ∀ s i, Meet.Reading.Sample B (p s i)) (Q : ∀ s i, Meet.Reading.Sample D (q s i))
    (hr : Meet.Clipping.Reports l a (Meet.Reading.reports Meet.Reading.cubes Q p) (weight d))
    (i : Position l a) (h : ∀ s, K.support (S s) ⊆ Meet.Reading.cubes.box (r s + 1))
    {M : ℕ} (hs : (fun s => (r s : ℝ)) =O[l] fun s => window a s ^ M)
    {X : ∀ s, (↥(S s) → A) → (↥(Meet.Reading.cubes.box (r s + 1)) → A) → ℝ}
    (hX : ∀ᶠ s in l, ∀ y x, |X s y x| ≤ 1) {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∀ᶠ n in atTop, (fun s =>
      Meet.Taylor.remainder (P s (i.val s)) (Q s (i.val s)) (h s) n k (X s))
        =O[l] fun s => a s ^ N :=
  Meet.Taylor.actual_window P Q ha hr i ((hp.previous_push hw hag i).and
    (hq.previous_push hw hag i)) h (weight_slow d) hs hX hk N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report
end

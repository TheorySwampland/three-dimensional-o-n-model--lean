module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Compare
import Mathlib.Tactic.Abel

/-! A fixed linear observation of the zeroth report layer uses the
actual base law and the same truncated signed variation at every visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Report

open Filter Asymptotics Reference Meet
open Meet.Detection Meet.Green Meet.Posterior Meet.Resolvent Meet.Trajectory Meet.Clipping
open scoped Topology

variable {ι X E V Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι}
  {t : Base ι V (E →L[ℝ] ℝ)} {r : ι → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
  {a : ι → ℝ} {y : ι → X} {v : ι → ℤ → V} {p : ι → ℤ → E →L[ℝ] ℝ}
  {target : ι → Y}

def raw (M : (E →L[ℝ] ℝ) →L[ℝ] Y) (t : Base ι V (E →L[ℝ] ℝ))
    (r : ι → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))) (s : ι) :
    FormalMultilinearSeries ℝ X Y :=
  M.compFormalMultilinearSeries (signal t r 0 s)

@[simp] theorem origin_raw (M : (E →L[ℝ] ℝ) →L[ℝ] Y) (hr : ∀ s, r s 0 = 0) (s : ι) :
    Path.origin (raw M t r s) = M (t.law s 0) := by
  simp only [Path.origin, raw, signal, layer, ContinuousLinearMap.compFormalMultilinearSeries_apply',
    FormalMultilinearSeries.add_apply, _root_.add_apply, constFormalMultilinearSeries_apply_zero,
    ContinuousMultilinearMap.uncurry0_apply, hr, _root_.zero_apply, map_zero, add_zero]

theorem bounded (M : (E →L[ℝ] ℝ) →L[ℝ] Y) (ht : Mild l t.law)
    (hr : Growth l (fun s => layer (r s))) : BoundedCoeff l (raw M t r) :=
  Path.Series.bounded_linear M (signal_bound ht hr 0)

/-- A report accurate at every fixed order remains accurate after any
fixed continuous linear observation. -/
theorem readout (M : (E →L[ℝ] ℝ) →L[ℝ] Y) (ha : PositiveScale l a)
    (h : t.Along l a r y v p) (htarget : ∀ N : ℕ,
      (fun s => M (p s 0) - target s) =O[l] fun s => a s ^ N) :
    Path.Move.Agree l a (Path.Move.values (raw M t r) (fun _ => y)) (fun _ => target) := by
  intro N
  filter_upwards [Trajectory.accurate ha h, eventually_ge_atTop N] with m hm hN
  have ht : (fun s => jet r m y s 0 - t.state v p s 0) =O[l] fun s => a s ^ N := by
    refine ((hm (Position.fixed ha 0)).neg_left.congr_left (fun _ => neg_sub _ _)).trans ?_
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one] with s hs hu
    rw [Real.norm_of_nonneg (pow_nonneg hs.le _)]
    exact pow_le_pow_of_le_one hs.le hu hN
  have hh := ((reading V M).isBigO_comp _ l).trans ht
  refine (hh.add (htarget N)).congr_left ?_
  intro s
  have hj : jet (raw M t r) m y s = M (jet (signal t r 0) m y s) :=
    Green.observe_jet (fun _ => M) (signal t r 0) m y s
  change _ = jet (raw M t r) m y s - target s
  rw [hj, signal_jet, map_sub, map_add]
  change M (jet r m y s 0).2 - M (p s 0 - t.law s 0) + (M (p s 0) - target s) = _
  rw [map_sub]
  abel

section

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {B : Reading.Tests A E} {l : Filter ℕ} {n : ℕ → ℕ}
  {t : Base ℕ V (E →L[ℝ] ℝ)} {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
  {D : Detector A X} {L : Layer.Word.Transform V (E →L[ℝ] ℝ)} {S : FormalMultilinearSeries ℝ V V}
  {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}
  {z z' : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
  {Λ : Reading.Exhaustion} {a : ℕ → ℝ} {y : ℕ → X} {target : ℕ → Y}

/-- The comparison may use any bounds certifying the same report tower.
The corrected reading is independent of these certificates. -/
theorem compare (M : (E →L[ℝ] ℝ) →L[ℝ] Y) (h : Layer.Word.Approach l n t Z₀ S L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (ha : PositiveScale l a) (hn : Large l a n) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hx : ∀ᶠ s in l, y s = D.read (z' s 0) - D.read (z s 0))
    (hv : Layer.Comparison l a Z₀ Λ t z')
    {d : ℕ → ℕ → ℝ} {c : ℝ} (H : ∀ s i, (Reading.reports Λ Z₀ z' s i).Control (d 2) c)
    (htarget : ∀ N : ℕ, (fun s => M (corrected t.law H s 0) - target s) =O[l] fun s => a s ^ N) :
    (∀ s, Path.origin (raw M t r s) = M (t.law s 0)) ∧ BoundedCoeff l (raw M t r) ∧
      Path.Move.Agree l a (Path.Move.values (raw M t r) (fun _ => y)) (fun _ => target) := by
  obtain ⟨v, d', c', H', hw, hv, ht⟩ := hv
  obtain ⟨hp, hz, hh⟩ := Reading.real Z₀ Λ h.law z' ha hw H'
  have he : ∀ᶠ s in l, y s =
      D.eval (entries (z' s 0)) - D.eval (B.cylinders.table (t.law s 0)) := by
    filter_upwards [hx] with s h₀
    rw [h.table]
    exact h₀
  have hvisit := (hh 0 D.sites).visit D he hv hp ht
  have halong := hs.trajectory a y v _ ha hn hy hvisit hz
  have hcorrect (s : ℕ) : corrected t.law H' s 0 = corrected t.law H s 0 := by
    unfold corrected
    congr 1
  refine ⟨fun s => origin_raw M hs.zero s, bounded M h.bound hs.growth, readout M ha halong ?_⟩
  intro N
  exact (htarget N).congr_left fun s => by rw [hcorrect s]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Report
end

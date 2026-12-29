module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Correlation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Tower
import Mathlib.Tactic.Ring

/-! Temporal decay of the full posterior on an actual interval.
Only the initial angular realization is used for separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Filter MeasureTheory Reference
open Recovery.Layer.Band
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N M L k : ℕ} {K : Channel (width r) A} {q p : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Sensor A 0 L}

open NonGaussian Meet.Reading Finset

theorem pull {T : Site → Word A r → Law A} {F : Hilbert p} {f : Word A N → ℝ}
    (hp : ∀ S x, 0 < entries p S x) (hf : Tree.Predicts T q.toMeasure p.toMeasure f F) :
    ∀ᶠ M in atTop, ∃ h : N ≤ Tree.combine M r, ∀ g : Word A M → ℝ,
      (∑ v, (entries p (box M) v * (Hilbert.sample p hp).average (box M) v F) * g v) =
        Meet.Mixing.mean q (box (Tree.combine M r))
          (fun w => f (Tree.extract h w) * (Tree.transition T w).mean g) := by
  filter_upwards [hf] with M hM
  obtain ⟨h,hcol⟩ := hM
  refine ⟨h,fun g => ?_⟩
  have he (v : Word A M) :
      entries p (box M) v * (Hilbert.sample p hp).average (box M) v F =
        ∑ w, entries q (box (Tree.combine M r)) w *
          (Tree.transition T w).mass v * f (Tree.extract h w) :=
    (Spatial.integral_average hp v F).symm.trans (hcol v)
  simp only [he, Meet.Mixing.mean, Law.mean, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  exact sum_congr rfl fun v _ => by ring

theorem decay (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℕ in atTop, ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Nonempty A] {r k N : ℕ} {B : ℝ}
      {K : Channel (width r) A} {q : ℕ → Letters A} (P : Sensor A 0 L),
      (∀ m (w : Word A m), P.mass ν w = entries (q 0) (box m) w) →
      Meet.Mixing.Interior K → (0 : Site) ∉ K.cell → 0 < r →
      ∀ (hq : ∀ j S x, 0 < entries (q j) S x)
        (hs : ∀ j < k+1, K.push (q j) = q (j+1)) (f : Word A N → ℝ),
        0 ≤ B → (∀ w, |f w| ≤ B) → Meet.Mixing.mean (q 0) (box N) f = 0 →
      ‖Spatial.tower hq ((Hilbert.tests (q 0)).expand (box N) f) (k+1) hs‖^2 ≤
        C * Real.sqrt (((N:ℝ)+1)/2^k) * B * B := by
  obtain ⟨C,hC,he⟩ := correlation hν
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with L hL A _ _ _ _ r k N B K q P ha hc ho hr hq hs f hB hf hz
  have hw : 3 ≤ width r := by unfold width; omega
  let F := (Hilbert.tests (q 0)).expand (box N) f
  have hs' : ∀ j < k, K.push (q j) = q (j+1) := fun j hj => hs j (Nat.lt_succ_of_lt hj)
  obtain ⟨hout,hg⟩ := Spatial.predicts hc hq f hs
  refine norm_sq (hq (k+1)) (hs k (Nat.lt_succ_self _)) (hq k) (Spatial.tower hq F k hs')
    (energy (hq (k+1)) hg hout hf hB ?_)
  filter_upwards [pull (hq (k+1)) hg] with M hM g hbg
  obtain ⟨h,heq⟩ := hM
  refine (congrArg abs (heq g)).trans_le ?_
  exact hL P ha h f _ hw hB hB hf (fun _ => Law.abs_mean_bound _ hbg) hz (remote hc ho k M g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

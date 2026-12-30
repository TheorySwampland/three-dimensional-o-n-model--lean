module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Linarith

/-! Evaluate each truncated translation in the Hilbert space of
the second letter law. The same cutoff is used for the potential and
for the primitives of the translation differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate translate_expand translate_zero)
open Meet.Correction (expand expand_apply)
open Carrier.Feedback (cutoff expand_one)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {M a m : ℕ} {e : Fin M → Site}

theorem expand_shifted (hQ : Homogeneous q) (v : ∀ k, Word A k → ℝ)
    {u : Site} (hu : ‖u‖ ≤ 1) (hm : a + 1 ≤ m) :
    expand (Hilbert.tests q) (box m)
      (fun x => partialField v a (Reference.shift u (Carrier.extend x))) =
        translate hQ u (cutoff q v (16*a)) := by
  let V (k : ℕ) (x : Word A m) := v k (slice u k x)
  have he : (fun x : Word A m => partialField v a (Reference.shift u (Carrier.extend x))) =
      ∑ k ∈ range (a+1), V k := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he, cutoff, show 16*a/16 = a by omega, map_sum, map_sum]
  refine sum_congr rfl fun k hk => ?_
  have ht : (1 : ℝ) + k ≤ m := by
    have := mem_range.mp hk
    exact_mod_cast (show 1+k ≤ m by omega)
  have hs := inside_move ((add_le_add hu le_rfl).trans ht)
  rw [expand_apply, translate_expand, Meet.Reading.Tests.expand_refine (Hilbert.tests q) hs]
  exact congrArg _ (funext fun x => congrArg (v k) (slice_energy_word hs x))

theorem expand_partial (hQ : Homogeneous q) (v : ∀ k, Word A k → ℝ) (hm : a + 1 ≤ m) :
    expand (Hilbert.tests q) (box m) (fun x => partialField v a (Carrier.extend x)) =
      cutoff q v (16*a) := by
  have h₀ (y : Site → A) : Reference.shift 0 y = y := funext fun i => congrArg y (zero_add _)
  simpa only [h₀, Meet.Restart.Layer.translate_zero, ContinuousLinearMap.id_apply] using
    expand_shifted hQ v (u := 0) (by simp) hm

theorem expand_scored (hQ : Homogeneous q) (hm : a + 1 ≤ m) (he : ∀ j, ‖e j‖ ≤ 1)
    (v : ∀ k, Word A k → ℝ) (c : ℝ) (b : Fin M → ∀ k, Word A k → ℝ) :
    (Hilbert.tests q).expand (box m) (scored v a m c e b) =
      cutoff q v (16*a) - c • (Hilbert.tests q).one -
        ∑ j, (translate hQ (e j) (cutoff q (b j) (16*a)) - cutoff q (b j) (16*a)) := by
  let U (w : ∀ k, Word A k → ℝ) (x : Word A m) := partialField w a (Carrier.extend x)
  let V (j : Fin M) (x : Word A m) := partialField (b j) a (Reference.shift (e j) (Carrier.extend x))
  have hs : scored v a m c e b = U v - c • (fun _ => (1:ℝ)) - ∑ j, (V j - U (b j)) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply]
    rfl
  have hv (w : ∀ k, Word A k → ℝ) : expand (Hilbert.tests q) (box m) (U w) =
      cutoff q w (16*a) := expand_partial hQ w hm
  have h₁ : expand (Hilbert.tests q) (box m) (fun _ => 1) = (Hilbert.tests q).one :=
    by rw [expand_apply, expand_one]
  rw [hs, ← expand_apply, map_sub, map_sub, map_smul, hv, h₁, map_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun j _ => ?_)
  rw [map_sub, hv, show expand (Hilbert.tests q) (box m) (V j) = _ from
    expand_shifted hQ (b j) (he j) hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

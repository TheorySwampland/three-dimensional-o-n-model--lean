module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Restore
import Mathlib.Tactic.Positivity

/-! A difference of translated readings is a continuous linear
test on the signed row, including during multilinear restoration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Translate (place)
open Offset (gain gain_later gain_mono sections length sections_top sections_move sections_iff)
open Window (evaluate)
open Word.Arm (Sampling)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {S L : ℕ → ℕ} {Z : ℕ → Letters A}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {b B D k n N M s : ℕ} {δ : ℝ} {v : Site}
    {F : ℕ → Row (Test.tests A) X}


def difference (h : τ v (box n) ⊆ box N) (h₀ : τ 0 (box n) ⊆ box N)
    (f : Reverse.Test A n) : Test.Dual A →L[ℝ] ℝ :=
  evaluate N (place h f) - evaluate N (place h₀ f)

def cheap (n : ℕ) (C : ℝ) (F : Row (Test.tests A) X)
    (d : Test.Dual A →L[ℝ] ℝ) :=
  ∀ k ≤ n, ‖d.compContinuousMultilinearMap (F.terms k)‖ ≤ C

omit [MeasurableSpace A] [BorelSpace A] in
theorem restore_bound (u : Sampling X (k+1))
    (F : X → Reverse.Row A N) (h : τ v (box n) ⊆ box N)
    (h₀ : τ 0 (box n) ⊆ box N) (f : Reverse.Test A n)
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, ‖x‖ ≤ 1 → |F x (place h f) - F x (place h₀ f)| ≤ C) :
    ‖(difference h h₀ f).compContinuousMultilinearMap (Ray.restore u F)‖ ≤ ‖u.restore‖*C := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  change ‖Ray.restore u F v ((Test.tests A).expand (box N) (place h f)) -
    Ray.restore u F v ((Test.tests A).expand (box N) (place h₀ f))‖ ≤ _
  rw [Ray.restore_apply,Ray.restore_apply,Reverse.crop_local le_rfl,
    Reverse.crop_local le_rfl,Reverse.lift_self,Reverse.lift_self,← _root_.sub_apply,← map_sub]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply u.restore.le_opNorm_of_le
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact hf _ (u.small i)

theorem Anchor.restore (h : Anchor b l L Z G) (ht : Tendsto L l atTop)
    (hu : Ray.priced l Z G) (u : ∀ k, Sampling X (k+1)) (k B : ℕ) (δ : ℝ) :
    ∃ c : ℕ, ∀ D : ℕ, ∀ᶠ s in l, ∀ t ∈ Set.Icc (c*L s) (D*L s),
      ∀ n ≤ limit B (L s), ∀ v ∈ box B, ∀ (h : τ (b^t • v) (box n) ⊆ box (S s))
        (h₀ : τ 0 (box n) ⊆ box (S s)) (f : Reverse.Test A n), (∀ x, |f x| ≤ 1) →
          ‖(difference h h₀ f).compContinuousMultilinearMap ((Ray.row u (G s)).terms k)‖ ≤
            gain δ (L s) := by
  cases k with
  | zero =>
    refine ⟨0,fun D => .of_forall fun s t _ n hn v hv h h₀ f hf => ?_⟩
    rw [Row.zero]
    have h₁ : (difference h h₀ f).compContinuousMultilinearMap
        (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => X) (Test.Dual A)) = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      exact map_zero (difference h h₀ f)
    rw [h₁,norm_zero]
    exact (Offset.gain_pos ..).le
  | succ k =>
    obtain ⟨j,c,_,h⟩ := h.2 k B (δ-1)
    refine ⟨c,fun D => ?_⟩
    filter_upwards [h D,hu.unit k,ht.eventually (gain_later ‖(u k).restore‖ (sub_lt_self δ one_pos))]
      with s hs hu ht t he n hn v hv h h₀ f hf
    rw [Ray.terms _ _ hu]
    refine (restore_bound _ _ _ _ _ (Offset.gain_pos ..).le (fun x hx => ?_)).trans ht
    exact (hs x hx _ he _ hn _ hv h h₀ f (Reverse.normAt_bound _ j zero_le_one hf)).trans_eq
      (mul_one _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end

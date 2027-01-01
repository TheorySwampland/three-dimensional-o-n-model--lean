module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Direction


/-! All finitely many scalar coordinates have a common bound along the moving detector, over the whole requested window and the closed unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field

open Finset PowerSeries WordJet Marginal Reference
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Actual.Update (Layers)
open Word.Arm (Sampling)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {i j k m n N : ℕ} (u : ∀ i, Sampling X (i+1)) (V : ℕ → X → Layers A)
    (R : FormalMultilinearSeries ℝ X X)

open Filter Asymptotics Meet
open Meet.Green (Controlled Slow slow_of_bound)
open Meet.Trajectory (Position)
open Real (exp)

variable {l : Filter ℕ} {a : ℕ → ℝ}
    {Q : ℕ → ℤ → FormalMultilinearSeries ℝ X X}
    (ha : PositiveScale l a)
    (hQ : ∀ i : Position l a, Controlled l a (fun s => Q s (i.val s)))

include ha hQ

theorem coefficient (i : ℕ) (h : Fin (u i).n) (j B : ℕ) :
    ∀ᶠ s in l, ∀ z : ℤ, (z.natAbs:ℝ) ≤ B * window a s →
      ‖(spike u i h).comp (Q s z) (j+1)‖ ≤ exp (window a s) := by
  obtain ⟨w,hw⟩ := Trajectory.maximum ha B
    (fun s z => (spike u i h).comp (Q s z) (j+1))
  have hh : Slow l a (fun s => (spike u i h).comp (Q s (w.val s)) (j+1)) :=
    Window.composition ha (hQ w) (fun n _ =>
      slow_of_bound ha (isBigO_const_const (spike u i h n) one_ne_zero _))
  filter_upwards [Window.slow_exp ha hh.norm one_pos] with s hs z hz
  rw [one_mul] at hs
  exact ((hw s).2 z (Nat.cast_le.mp (hz.trans (lower_depth a B s)))).trans hs

theorem bounded (k B : ℕ) :
    ∀ᶠ s in l, ∀ z : ℤ, (z.natAbs:ℝ) ≤ B * window a s →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ j < k, ∀ i < k, ∀ h : Fin (u i).n,
      |(spike u i h).comp (Q s z) (j+1) (fun _ => x)| ≤ exp (window a s) := by
  have he (i : ℕ) := (eventually_all_finset (range k)).mpr fun j _ =>
    (eventually_all.mpr fun h => coefficient u ha hQ i h j B)
  filter_upwards [(eventually_all_finset (range k)).mpr (fun i _ => he i)]
    with s hs z hz x hx j hj i hi h
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (hs i (mem_range.mpr hi) j (mem_range.mpr hj) h z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field
end

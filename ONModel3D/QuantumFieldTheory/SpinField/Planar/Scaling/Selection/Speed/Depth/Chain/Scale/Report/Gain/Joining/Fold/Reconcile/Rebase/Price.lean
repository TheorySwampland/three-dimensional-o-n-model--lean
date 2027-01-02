module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Past

/-! Charge a scalar substitution once for the whole word. The sum of the finite-degree prices is subexponential in the absolute displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase

open Finset Filter WordJet PowerSeries
open Lag (replace)
open Lag.Panel (compositionPrice)
open Meet.Trajectory (Growth Mild mild_sum mild_prod layer)
open Meet.Resolvent (Sequence)
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {x : X} {k : ℕ} {E : ℝ} {f g : X → Direction}

def price (T : FormalMultilinearSeries ℝ X X) (k : ℕ) :=
  ∑ n ∈ range (k+1), compositionPrice T n

theorem positive (T : FormalMultilinearSeries ℝ X X) (k : ℕ) : 0 ≤ price T k :=
  sum_nonneg fun _ _ => Lag.Panel.composition_nonneg ..

theorem bound (T : FormalMultilinearSeries ℝ X X) (hE : 0 ≤ E)
    (hf : ∀ z, ‖z‖ ≤ 1 → testNorm k 1 (f z) ≤ E) (hx : ‖x‖ ≤ 1) :
    testNorm k 1 (replace T f x) ≤ price T k * E := by
  simp only [price,sum_mul,testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  refine sum_le_sum fun n hn => Lag.Panel.replace_bound T hE ?_ hx
  intro i hi z hz
  refine le_trans ?_ (hf z hz)
  simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k 1 (hi.trans (mem_range_succ_iff.mp hn)) (f z)

theorem difference (T : FormalMultilinearSeries ℝ X X) (hE : 0 ≤ E)
    (hf : ∀ z, ‖z‖ ≤ 1 → testNorm k 1 (f z-g z) ≤ E) (hx : ‖x‖ ≤ 1) :
    testNorm k 1 (replace T f x - replace T g x) ≤ price T k * E := by
  rw [← Lag.Panel.replace_sub]
  exact bound T hE hf hx

theorem mild {Z : ℕ → ℤ → FormalMultilinearSeries ℝ X X} (h : Growth l Z) (k : ℕ) :
    Meet.Trajectory.Mild l (fun s i => price (Z s i) k) := by
  refine mild_sum (S := range (k+1)) (z := fun n s i => compositionPrice (Z s i) n) ?_
  intro n _
  refine mild_sum (S := univ) (z := fun c : Composition n => fun s i =>
    ‖(Arm.sample X c.length).restore‖ * ∏ r, ‖Z s i (c.blocksFun r)‖) ?_
  intro c _
  exact (Meet.Trajectory.Mild.const _ _).mul (mild_prod (S := univ)
    (z := fun r s i => ‖Z s i (c.blocksFun r)‖) (fun _ _ => (h _).norm))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ)))}

theorem available (h : Growth l (fun s => layer (R s))) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i : ℕ,
      price (Lag.Ordinary.argument R s (-(i:ℤ))) k ≤ C * Real.exp (ε*i) := by
  obtain ⟨C,hC,hp⟩ := mild (Lag.Ordinary.argument_growth h) k ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hp] with s hs i
  have hh := (Real.le_norm_self _).trans (hs (-(i:ℤ)))
  simpa only [Meet.Green.discount,Int.natAbs_neg,Int.natAbs_natCast] using! hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase
end

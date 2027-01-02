module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Perturb.Window

/-! An order bound on the whole input word controls every lower coefficient with its own substitution estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb

open Network Real Filter Finset WordJet PowerSeries
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Margin)
open Contact (Words Initial Valid Controlled Realization fill code)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone} {r : Realization b t} {f g : Words t → Direction}
    {j k L : ℕ} {K A B H M δ c σ ε : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {s : ℕ} {x : X} {T : FormalMultilinearSeries ℝ X X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ} {D : ℝ} {R : ℕ → F.Tone → ℝ}

open Rebase (price probeAt)
open Contact (probe fraction)
open Meet.Weight (start)

variable {q : ℕ} {η η' : ℝ}

theorem price_le (T : FormalMultilinearSeries ℝ X X) (hq : q ≤ k) :
    price T q ≤ price T k := by
  unfold price
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ =>
    Lag.Panel.composition_nonneg ..

theorem test_le (v : Direction) (hq : q ≤ k) : testNorm q 1 v ≤ testNorm k 1 v := by
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => abs_nonneg _

def Order (p : ℕ → ℕ → List Signal.Mark → X → Direction) (b : Book κ) (ε : ℝ)
    (s j : ℕ) (t : F.Tone) (k q : ℕ) (η σ : ℝ) : Prop :=
  ∀ T : FormalMultilinearSeries ℝ X X, T 0 = 0 → price T k ≤ exp (η*j) →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ g : Words t → Direction,
    (∀ w, Ready ε t j w → testNorm k 1 (probeAt b p s j t T x w-g w) ≤ exp (-(4*σ)*j)) →
    |coeff q (Lag.replace T (Short.read b.unit b.base b.left b.right p s j t) x) -
     coeff q ((code b t).finish C (fill b t g))| ≤ exp (-(σ/2)*j)

theorem Order.mono (h : Order p b ε s j t k q η σ) (hη : η' ≤ η) :
    Order p b ε s j t k q η' σ :=
  fun T hT he => h T hT (he.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg j))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb
end

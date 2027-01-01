module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Quadratic

/-! Use one real parameter for the base curve, the perturbation and all higher-order remainder estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical

open Filter MeasureTheory NonGaussian
open Actual.Jet (Tame Panel)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Polynomial (multiply nonlinear)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {U V : ℕ → Panel A X S}
    {m N : ℕ} {K : Channel (width m) A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {η : ℝ} {hc : Meet.Mixing.Interior K}

omit [Nonempty A] in
theorem parameter {W : Panel A (X × ℝ) S} (hw : Tame l R p q W) (t : ℕ) :
    Tame l R p q (fun s (x : X × ℝ) i => W s (x.1,x.2^t) i) := by
  refine pull hw (fun x : X × ℝ => (x.1,x.2^t)) ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (show max ‖x.1‖ ‖x.2‖ ≤ 1 from hx)
  refine max_le h₁ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h₂

omit [Nonempty A] in
theorem coefficient {W : Panel A (X × ℝ) S} (hw : Tame l R p q W) (j : ℕ) :
    Tame l R p q (fun s (x : X × ℝ) i => x.2^j • W s x i) := by
  refine pull (multiply hw j) (fun x : X × ℝ => (x,x.2)) ?_
  intro x hx
  exact max_le hx (max_le_iff.mp (show max ‖x.1‖ ‖x.2‖ ≤ 1 from hx)).2

omit [Nonempty A] in
theorem simultaneous {W : Panel A ((X × ℝ) × ℝ) S} (hw : Tame l R p q W) (j : ℕ) :
    Tame l R p q (fun s (x : X × ℝ) i => W s (x,x.2^j) i) := by
  refine pull (parameter hw j) (fun x : X × ℝ => (x,x.2)) ?_
  intro x hx
  exact max_le hx (max_le_iff.mp (show max ‖x.1‖ ‖x.2‖ ≤ 1 from hx)).2

def sample (U V : ℕ → Panel A X S) (N J : ℕ) : Panel A (X × ℝ) S :=
  fun s x i => Polynomial.leading (fun n => U n s x.1 i) N (x.2^8) +
    x.2^J • Polynomial.leading (fun n => V n s x.1 i) N (x.2^8)

omit [Nonempty A] in
theorem sample_tame (hu : ∀ n < N, Tame l R p q (U n)) (hv : ∀ n < N, Tame l R p q (V n))
    (J : ℕ) : Tame l R p q (sample U V N J) :=
  (parameter (Polynomial.leading_tame hu) 8).add
    (coefficient (parameter (Polynomial.leading_tame hv) 8) J)

omit [NormedAddCommGroup X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem sample_eq (U V : ℕ → Panel A X S) (s : ℕ) (x : X) (i N J : ℕ) (y : ℝ) :
    y^8 • sample U V N J s (x,y) i =
      curve (fun n => U n s x i) N (y^8) + y^J • curve (fun n => V n s x i) N (y^8) := by
  rw [Polynomial.curve_eq,Polynomial.curve_eq,sample,smul_add,smul_comm (y^J)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end

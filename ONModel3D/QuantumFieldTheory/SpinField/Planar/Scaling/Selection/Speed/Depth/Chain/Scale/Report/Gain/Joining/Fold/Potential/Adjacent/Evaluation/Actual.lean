module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Center

/-! Use the genuine row, posterior observation, and re-centered marked field in the formal sample model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor.Marginal.Grade (linked agrees basis mono span)
open Actual.Overlap.Interpolation (whole)
open Actual.Update.Power (extract weight_power)
open scoped Classical

variable {N m n d k h : ℕ} {F G : Direction} {f g : ℝ → ℝ}

open Actual.Ancestor
open Selection.Path (origin)
open Selection.Path.Series (origin_comp)
open Lag (replace)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : FormalMultilinearSeries ℝ E E} {x : E} {u v : E → Direction}

open Recovery.Letter (Word)
open Actual.Ancestor
open Actual.Reverse (Row Test lift)
open Posterior (crop)
variable {A : Type} [Fintype A] {s r : ℕ} {hn : r ≤ s}
    {R : Row A s} {P : E → ℕ → Row A s} {U : ℝ → Row A s}
    {G₀ : E → Word A r → Direction} {V : ℝ → Test A r}

open Actual.Jet (Fields Laws)
open Meet.Reading (Hilbert positive)
open Reference
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {κ : ℝ} {q : ℕ → ℕ → Letters A} {S : ℕ → ℕ} {r' : ℕ}

def rawRow (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (F : Laws A E S) (s i n : ℕ) (x : E) :=
  row (Update.average (positive (hq s i) hκ) (S s)) (fun w d => F s w d i) n x

def field (V : Fields E q) (s i n : ℕ) (x : E) := marked (fun w d => V s w d i) n x

def reading (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (F : Laws A E S) (V : Fields E q) (s i n : ℕ) (hn : r ≤ S s) (hu : r' ≤ r)
    (f : Test A r) (x : E) :=
  covariance (rawRow hκ hq F s i n x) hn f
    (lift hu (Center.observe (positive (hq s i) hκ) r' (field V s i n x)))

def formal (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (F : Laws A E S) (V : Fields E q) (s i : ℕ) (hn : r ≤ S s) (hu : r' ≤ r)
    (f : Test A r) (x : E) :=
  Insert.pair (Advance.panel_read hκ hq F s x i hn) f (crop hu (Cell.value hκ hq V s x i r'))

theorem actual (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (F : Laws A E S) (V : Fields E q) (s i : ℕ)
    (hF : ∀ d, Jet.Graded (d+1) (fun w => F s w d i))
    (hV : ∀ d, Jet.Graded d (fun w => V s w d i))
    (hk : k < n) (hT : T 0 = 0) (x : E) (hn : r ≤ S s) (hu : r' ≤ r) (f : Test A r) :
    Models k (n^2+n^2+n^2) T x
      (formal hκ hq F (Center.corrected hκ hq F V) s i hn hu f)
      (fun t => reading hκ hq F V s i n hn hu f (Coordinate.curve n T x t)) := by
  have ht := observed (Update.average (positive (hq s i) hκ) (S s)) (fun w d => F s w d i)
    hF ((lift hu).comp (Center.observe (positive (hq s i) hκ) r')) (fun w d => V s w d i)
    hV hk hT x hn f
  exact ht.congr (fun w => (centered hκ hq F V s w i hn hu f).symm) (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end

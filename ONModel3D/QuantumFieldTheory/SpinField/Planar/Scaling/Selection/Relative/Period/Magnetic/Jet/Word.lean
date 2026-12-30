module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Record

/-! A first order Euler law for analytic functions of the magnetic
table propagates to every insertion word. Only the value and speed
of the original feedback need a separate identification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction

open Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Separated (along speed)
open scoped Matrix

variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {F : ι → MvPowerSeries ι ℝ} {M n : ℕ} {hz : ∀ i, constantCoeff (F i) = 0}
    {d : Direction ι X}

structure Evaluation (d : Direction ι X) (F : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (hz : ∀ i, constantCoeff (F i) = 0) where
  value : ℕ → (X → ℝ) → Separated.Quotient F M
  initial : ∀ k f, AnalyticAt ℝ f (d.point k) → Separated.residue hz (value k f) = f (d.point k)
  chain : ∀ k f, AnalyticAt ℝ f (d.point k) →
    ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n),
      euler n (along hn ψ (value k f)) =
        ∑ i, along hn ψ (value (k+1) (d.step k i f)) * speed ψ i

namespace Evaluation

variable (q : Evaluation d F M hz) {k : ℕ} {f : X → ℝ}

def follow (k : ℕ) (f : X → ℝ) : List ι → Separated.Quotient F M
  | [] => q.value k f
  | i :: w => follow (k+1) (d.step k i f) w

theorem constant (hf : AnalyticAt ℝ f (d.point k)) (w : List ι) :
    Separated.residue hz (q.follow k f w) = d.read k f w := by
  induction w generalizing k f with
  | nil => exact q.initial k f hf
  | cons i w ih => rw [follow,read]; exact ih (d.step_analytic hf i)

theorem euler_word (hf : AnalyticAt ℝ f (d.point k)) (w : List ι)
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    euler n (along hn ψ (q.follow k f w)) =
      ∑ i, along hn ψ (q.follow k f (w ++ [i])) * speed ψ i := by
  induction w generalizing k f with
  | nil => exact q.chain k f hf n hn ψ
  | cons i w ih => exact ih (d.step_analytic hf i)

variable [DecidableEq ι] {K U : Matrix ι ι (Separated.Quotient F M)}
    {g : ι → ι → X → ℝ}

def rows (hg : ∀ i j, AnalyticAt ℝ (g i j) (d.point 0))
    (A : Metric.Change ι (Separated.Quotient F M))
    (hA : A.val.map (Separated.residue hz) = 1)
    (hU : ∀ i j, Metric.feedback A U i j = q.value 0 (g i j))
    (hv : ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n),
      ((along hn ψ).mapMatrix (A.val*K)).mulVec (speed ψ) = speed ψ) :
    RowData F M hz K U (fun i j w => Complex.ofReal (d.read 0 (g i j) w)) where
  change := A
  value i j := q.follow 0 (g i j)
  normal := hA
  first := hU
  seed i j w := congrArg Complex.ofReal (q.constant (hg i j) w)
  velocity := hv
  direction _ hn ψ i j w := q.euler_word (hg i j) w hn ψ

end Evaluation
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction
end

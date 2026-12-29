module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Separated
public import Mathlib.Data.Matrix.Mul

/-! Differentiate the original drift before passing to the common
quotient. The resulting matrix annihilates each Euler velocity.
The frame identity only needs to hold on these velocities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated

open Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

variable {ι α : Type} {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}

def differential (F : ι → MvPowerSeries ι ℝ) (M : ℕ) : Matrix ι ι (Quotient F M) :=
  Matrix.of fun i j => project F M (read F M (pderiv j (F i)))

def along (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    Quotient F M →+* Jet ℂ n :=
  ((realForm n).val.comp (evaluate hn ψ)).toRingHom

def speed (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) : Column ι n :=
  fun i => euler n (position ψ i)

variable [Fintype ι] [DecidableEq ι] {K L : Matrix ι ι (Quotient F M)}
    {T : Observation ι α} {y : α → Quotient F M}

theorem stationary_speed (hz : ∀ i, constantCoeff (F i) = 0)
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    ((along hn ψ).mapMatrix (differential F M)).mulVec (speed ψ) = 0 := by
  funext j
  exact Cotangent.stationary ψ hz hn j

theorem mark_action (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (v : Column ι n) :
    columns (Period.project (evaluate hn ψ) (fun i j => K j i)) v =
      ((along hn ψ).mapMatrix K).mulVec v := by
  funext j
  rw [columns_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem transport_map (ht : K * differential F M = L * K)
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    (along hn ψ).mapMatrix K * (along hn ψ).mapMatrix (differential F M) =
      (along hn ψ).mapMatrix L * (along hn ψ).mapMatrix K := by
  let f : Matrix ι ι (Quotient F M) →+* Matrix ι ι (Jet ℂ n) := (along hn ψ).mapMatrix
  exact (f.map_mul K _).symm.trans ((congrArg f ht).trans (f.map_mul L _))

theorem transport_action (ht : K * differential F M = L * K)
    (hl : ∀ i j, L i j = y (T.shift (T.row i) j))
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (j : ι) :
    let c := Period.project (evaluate hn ψ) (fun i j => K j i)
    ∑ i, Axis.derivative ψ j i • c i =
      generator T (fun z => (evaluate hn ψ (y z)).val) (c j) := by
  intro c
  funext k
  rw [generator,columns_apply,Finset.sum_apply]
  have h := congrFun (congrFun (transport_map ht hn ψ) k) j
  rw [Matrix.mul_apply,Matrix.mul_apply] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · refine Finset.sum_congr rfl fun i _ => ?_
    change along hn ψ (L k i) * along hn ψ (K i j) = _
    rw [hl,mul_comm]
    rfl

theorem root_motion {hn : n ≤ M} {ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n}
    (hz : ∀ i, constantCoeff (F i) = 0)
    (ht : K * differential F M = L * K)
    (hv : ((along hn ψ).mapMatrix K).mulVec (speed ψ) = speed ψ) :
    ((along hn ψ).mapMatrix L).mulVec (speed ψ) = 0 := by
  have h := transport_map ht hn ψ
  calc
    _ = ((along hn ψ).mapMatrix L).mulVec
        (((along hn ψ).mapMatrix K).mulVec (speed ψ)) := by rw [hv]
    _ = 0 := by rw [Matrix.mulVec_mulVec,← h,← Matrix.mulVec_mulVec,stationary_speed hz,
      Matrix.mulVec_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated
end

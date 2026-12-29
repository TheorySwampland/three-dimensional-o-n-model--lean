module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Metric

/-! A raw insertion into an arbitrary scalar reading calibrates
the observed frame. Only the centered detector and the two-point
reading have to be specified separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark

open Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open Separated (along speed)
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} {M n : ℕ} {hz : ∀ i, constantCoeff (F i) = 0}

theorem ordinary_product {S : Type} [CommRing S] (φ : S →+* ℝ)
    {A K : Matrix ι ι S} (ha : A.map φ = 1) (hk : K.map φ = 1) (i j : ι) :
    φ ((A*K) j i) = if i = j then 1 else 0 := by
  have h : (A*K).map φ = 1 := by rw [Matrix.map_mul,ha,hk,one_mul]
  have hi := congrFun (congrFun h j) i
  simpa only [Matrix.map_apply,Matrix.one_apply,eq_comm] using hi

variable {R : Type*} (D : R → ι → R) (o : R → ℝ) (L : ι → ι → R)
    (p : R → Separated.Quotient F M)
    {B : R → ι → R} {x : ι → R}
    {A : Metric.Change ι (Separated.Quotient F M)}
    {H K U : Matrix ι ι (Separated.Quotient F M)}

set_option maxHeartbeats 450000 in
theorem calibrated
    (hx : ∀ i, p (x i) = Separated.project F M (read F M (X i)))
    (ha : ∀ i j, p (B (x i) j) = A.val i j)
    (hd : ∀ r i, p (B r i) = ∑ j, p (D r j) * A.val j i)
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (hB : ∀ r, euler n (along hn ψ (p r)) =
      ∑ i, along hn ψ (p (B r i)) * ((along hn ψ).mapMatrix K).mulVec (speed ψ) i) :
    ((along hn ψ).mapMatrix (A.val*K)).mulVec (speed ψ) = speed ψ ∧
    ∀ r, euler n (along hn ψ (p r)) = ∑ i, along hn ψ (p (D r i)) * speed ψ i := by
  have h (i) : euler n (along hn ψ (p (x i))) = speed ψ i := by rw [hx]; rfl
  let v := ((along hn ψ).mapMatrix K).mulVec (speed ψ)
  let f : Matrix ι ι (Separated.Quotient F M) →+* Matrix ι ι (Jet ℂ n) :=
    (along hn ψ).mapMatrix
  have hv : (f A.val).mulVec v = speed ψ := by
    funext j
    have e := (h j).symm.trans (hB (x j))
    simp only [ha] at e
    exact e.symm
  constructor
  · exact (congrArg (fun m => Matrix.mulVec m (speed ψ)) (f.map_mul A.val K)).trans
      ((Matrix.mulVec_mulVec (speed ψ) _ _).symm.trans hv)
  · intro r
    refine (hB r).trans (Eq.trans ?_ (congrArg (fun a : ι → Jet ℂ n =>
      ∑ i, along hn ψ (p (D r i)) * a i) hv))
    simp only [hd,map_sum,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = along hn ψ (p (D r j)) * ∑ i, along hn ψ (A.val j i) * v i
    simp only [Finset.mul_sum,mul_assoc]
    rfl

def test
    (hx : ∀ i, p (x i) = Separated.project F M (read F M (X i)))
    (ha : ∀ i j, p (B (x i) j) = A.val i j)
    (hd : ∀ r i, p (B r i) = ∑ j, p (D r j) * A.val j i)
    (hs : ∀ r, Separated.residue hz (p r) = o r)
    (hA : A.val.map (Metric.zeroMap (F := F) (M := M) hz) = 1)
    (hK : K.map (Metric.zeroMap (F := F) (M := M) hz) = 1)
    (hP : K * Separated.differential F M = U * K)
    (hL : ∀ i j, Metric.feedback A U i j = p (L i j))
    (hH : Hᵀ = H) (hU : H*U = Uᵀ*H)
    (hB : ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n), ∀ r,
      euler n (along hn ψ (p r)) =
        ∑ i, along hn ψ (p (B r i)) * ((along hn ψ).mapMatrix K).mulVec (speed ψ) i) :
    Test F (observe D o L) hz (H.map (Metric.zeroMap (F := F) (M := M) hz)) M := by
  have hu (i j : ι) : Metric.feedback A U i j =
      readout D L p ((observe D o L).shift ((observe D o L).row i) j) :=
    (hL i j).trans (first D o L p i j).symm
  have ht : (A.val*K)*Separated.differential F M = Metric.feedback A U*(A.val*K) :=
    conjugate (B := Separated.Quotient F M) A (K := K) (U := U) hP
  refine Separated.Record.test
    (Metric.record (F := F) (hz := hz) (T := observe D o L) (value := readout D L p)
      (A := A) (H := H) (U := U) (fun i j => (A.val*K) j i) hH hU
      (Metric.ordinary_normalized (hz := hz) A H hA) hu (seed D o L p hz hs) ?_ ?_)
  · exact ordinary_product (S := Separated.Quotient F M) (A := A.val) (K := K)
      (Metric.zeroMap (F := F) (M := M) hz) hA hK
  · intro n hn ψ
    obtain ⟨hv,hD⟩ := calibrated D p (A := A) (K := K) hx ha hd hn ψ (hB n hn ψ)
    exact sense D o L p hz ht hL hn ψ hv hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark
end

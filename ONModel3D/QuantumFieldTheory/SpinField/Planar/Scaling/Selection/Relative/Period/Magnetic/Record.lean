module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Test

/-! The constant value, directional Euler law and first entry of each
magnetic row suffice for the measured period. The empty row is supplied
by the stationary velocity identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Separated (along speed)
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} {M : ℕ} {hz : ∀ i, constantCoeff (F i) = 0}
    {A : Metric.Change ι (Separated.Quotient F M)}
    {H K U : Matrix ι ι (Separated.Quotient F M)}
    {y : ι → ι → List ι → ℂ}

private def next (z : ι × ι × List ι) (k : ι) := (z.1,z.2.1,z.2.2 ++ [k])

omit [Fintype ι] [DecidableEq ι] in
private theorem next_fold (i j : ι) (u w : List ι) :
    w.foldl next (i,j,u) = (i,j,u ++ w) := by
  induction w generalizing u with
  | nil => simp
  | cons k w ih =>
    rw [List.foldl_cons,next,ih,List.append_assoc,List.singleton_append]

/-- The change of basis is read on the separated quotient. Its action on
the velocity needs verification only after specialization to each jet. -/
theorem row_record (p : ι → ι → List ι → Separated.Quotient F M)
    (hA : A.val.map (Metric.zeroMap hz) = 1)
    (hK : K.map (Metric.zeroMap hz) = 1)
    (hP : K * Separated.differential F M = U * K)
    (hH : Hᵀ = H) (hU : H*U = Uᵀ*H)
    (hL : ∀ i j, Metric.feedback A U i j = p i j [])
    (hs : ∀ i j l, (Separated.residue hz (p i j l) : ℂ) = y i j l)
    (hv : ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n),
      ((along hn ψ).mapMatrix (A.val*K)).mulVec (speed ψ) = speed ψ)
    (hd : ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) i j l,
      euler n (along hn ψ (p i j l)) =
        ∑ k, along hn ψ (p i j (l ++ [k])) * speed ψ k) :
    Nonempty (Separated.Record (Canonical.register y) F hz (H.map (Metric.zeroMap hz)) M) := by
  let q := fun z : ι × ι × List ι => p z.1 z.2.1 z.2.2
  let o := Separated.residue hz ∘ q
  let L := fun i j : ι => (i,j,([] : List ι))
  have he : Mark.observe next o L = Canonical.register y := by
    unfold Mark.observe
    congr 1
    funext i j w
    rw [show L i j = (i,j,[]) from rfl,next_fold,List.nil_append]
    exact hs i j w
  have ht := Mark.conjugate A (K := K) (U := U) hP
  rw [← he]
  refine ⟨Metric.record (F := F) (hz := hz) (T := Mark.observe next o L)
    (value := Mark.readout next L q) (A := A) (H := H) (U := U)
    (fun i j => (A.val*K) j i) hH hU (Metric.ordinary_normalized A H hA)
    (fun i j => (hL i j).trans (Mark.first next o L q i j).symm)
    (Mark.seed next o L q hz (fun _ => rfl)) ?_ ?_⟩
  · exact Mark.ordinary_product (A := A.val) (K := K) (Metric.zeroMap hz) hA hK
  · intro n hn ψ
    exact Mark.sense next o L q hz ht hL hn ψ (hv n hn ψ)
      (fun z => hd n hn ψ z.1 z.2.1 z.2.2)

/-- A family of feedback readings at a fixed cutoff. The matrix
`change` takes the local neutral basis to detector coordinates. -/
structure RowData (F : ι → MvPowerSeries ι ℝ) (M : ℕ) (hz : ∀ i, constantCoeff (F i) = 0)
    (K U : Matrix ι ι (Separated.Quotient F M)) (y : ι → ι → List ι → ℂ) where
  change : Metric.Change ι (Separated.Quotient F M)
  value : ι → ι → List ι → Separated.Quotient F M
  normal : change.val.map (Separated.residue hz) = 1
  first : ∀ i j, Metric.feedback change U i j = value i j []
  seed : ∀ i j l, (Separated.residue hz (value i j l) : ℂ) = y i j l
  velocity : ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n),
    ((along hn ψ).mapMatrix (change.val*K)).mulVec (speed ψ) = speed ψ
  direction : ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) i j l,
    euler n (along hn ψ (value i j l)) =
      ∑ k, along hn ψ (value i j (l ++ [k])) * speed ψ k

theorem RowData.test (d : RowData F M hz K U y)
    (hK : K.map (Separated.residue hz) = 1)
    (hP : K * Separated.differential F M = U * K)
    (hG : ∃ H : Matrix ι ι (Separated.Quotient F M),
      Hᵀ = H ∧ H*U = Uᵀ*H ∧ H.map (Separated.residue hz) = 1) :
    Nonempty (Test F (Canonical.register y) hz (1 : Matrix ι ι ℝ) M) := by
  obtain ⟨H,hH,hU,h₀⟩ := hG
  have hb : H.map (Metric.zeroMap hz) = 1 := h₀
  have d' := row_record (F := F) (M := M) (hz := hz) (y := y)
    (A := d.change) (K := K) (U := U) (H := H) d.value
    d.normal hK hP hH hU d.first d.seed d.velocity d.direction
  rw [hb] at d'
  exact d'.map (Separated.Record.test (F := F) (M := M) (hz := hz)
    (T := Canonical.register y) (G := (1 : Matrix ι ι ℝ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Metric.Matrix

/-! The observed Gram matrix lives on the same separated quotient
as the period increment and the observation. Each stationary jet
therefore evaluates all three in the same coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Metric

open Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open scoped Matrix

set_option maxHeartbeats 350000

private theorem sum_reciprocity {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (φ : R →+* S)
    (A : (Matrix ι ι R)ˣ) {H U : Matrix ι ι R} (hH : Hᵀ = H) (hU : H*U = Uᵀ*H) (i j : ι) :
    (∑ k, φ (gram A H i k) * φ (feedback A U k j)) =
      ∑ k, φ (gram A H j k) * φ (feedback A U k i) := by
  have ht : (gram A H * feedback A U)ᵀ = gram A H * feedback A U := by
    rw [Matrix.transpose_mul,gram_swap A hH,reciprocity A hU]
  have he := congrArg φ (congrArg (fun (D : Matrix ι ι R) => D j i) ht)
  change φ (∑ k, gram A H i k * feedback A U k j) =
    φ (∑ k, gram A H j k * feedback A U k i) at he
  simpa only [map_sum,map_mul] using he

/-- Matrix units with the matrix operations induced by the coefficient ring. -/
abbrev Change (ι : Type) [Fintype ι] [DecidableEq ι] (R : Type) [CommRing R] :=
  (Matrix ι ι R)ˣ

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} {M n : ℕ} {T : Observation ι α}
    {hz : ∀ i, constantCoeff (F i) = 0}

abbrev zeroMap (hz : ∀ i, constantCoeff (F i) = 0) : Separated.Quotient F M →+* ℝ :=
  (Separated.residue (F := F) (M := M) hz).toRingHom

def ordinary (hz : ∀ i, constantCoeff (F i) = 0)
    (A : Change ι (Separated.Quotient F M)) (H : Matrix ι ι (Separated.Quotient F M)) :
    Matrix ι ι ℝ :=
  (gram A H).map (zeroMap (F := F) (M := M) hz)

theorem ordinary_positive
    (A : Change ι (Separated.Quotient F M)) {H : Matrix ι ι (Separated.Quotient F M)}
    (hH : (H.map (zeroMap (F := F) (M := M) hz)).PosDef) :
    (ordinary (F := F) (M := M) hz A H).PosDef := by
  unfold ordinary
  exact map_gram_positive (R := Separated.Quotient F M) (H := H) (zeroMap (F := F) (M := M) hz) A hH

theorem ordinary_normalized
    (A : Change ι (Separated.Quotient F M)) (H : Matrix ι ι (Separated.Quotient F M))
    (hA : A.val.map (zeroMap (F := F) (M := M) hz) = 1) :
    ordinary (F := F) (M := M) hz A H = H.map (zeroMap (F := F) (M := M) hz) := by
  unfold ordinary
  exact map_gram_of_unit (R := Separated.Quotient F M) (zeroMap (F := F) (M := M) hz) A H hA

variable {A : Change ι (Separated.Quotient F M)}
    {H U : Matrix ι ι (Separated.Quotient F M)} {value : α → Separated.Quotient F M}

/-- The stored table in `Period.columns` lists its columns first. -/
theorem feedback_read (hL : ∀ i j, feedback A U i j = value (T.shift (T.row i) j))
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    generator T (fun z => (Separated.evaluate hn ψ (value z)).val) =
      columns (Period.project (Separated.evaluate hn ψ) (feedback A U)ᵀ) := by
  apply congrArg columns
  funext j i
  change (Separated.evaluate hn ψ (value (T.shift (T.row i) j))).val =
    (Separated.evaluate hn ψ (feedback A U i j)).val
  exact congrArg (fun x : Separated.Quotient F M => (Separated.evaluate hn ψ x).val) (hL i j).symm

theorem jet_reciprocity (hH : Hᵀ = H) (hU : H*U = Uᵀ*H)
    (hL : ∀ i j, feedback A U i j = value (T.shift (T.row i) j))
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    let y := fun z => (Separated.evaluate hn ψ (value z)).val
    let B := Period.project (Separated.evaluate hn ψ) (gram A H)
    ∀ i j, (∑ k, B i k * y (T.shift (T.row k) j)) =
      ∑ k, B j k * y (T.shift (T.row k) i) := by
  dsimp only
  intro i j
  let φ : Separated.Quotient F M →ₐ[ℝ] Jet ℂ n :=
    (realForm n).val.comp (Separated.evaluate hn ψ)
  have he := sum_reciprocity (R := Separated.Quotient F M) (H := H) (U := U) φ.toRingHom A hH hU i j
  simp only [hL] at he
  exact he

def record {G : Table ι ℝ} (mark : Table ι (Separated.Quotient F M))
    (hH : Hᵀ = H) (hU : H*U = Uᵀ*H)
    (hG : ordinary (F := F) (M := M) hz A H = G)
    (hL : ∀ i j, feedback A U i j = value (T.shift (T.row i) j))
    (hSeed : ∀ z, (Separated.residue (F := F) (M := M) hz (value z) : ℂ) = T.seed z)
    (hNormal : ∀ i j, Separated.residue (F := F) (M := M) hz (mark i j) = if i = j then 1 else 0)
    (hSense : ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n),
      let y := fun z => (Separated.evaluate hn ψ (value z)).val
      let K := Period.project (Separated.evaluate hn ψ) mark
      let v := fun i => euler n (position ψ i)
      (∀ z, euler n (y z) = ∑ i, y (T.shift z i) * v i) ∧
      (∀ j, ∑ i, Axis.derivative ψ j i • K i = generator T y (K j)) ∧ columns K v = v) :
    Separated.Record T F hz G M where
  value := value
  mark := mark
  gram := gram A H
  seed := hSeed
  normal := hNormal
  ordinary i j := congrArg (fun D : Matrix ι ι ℝ => D i j) hG
  swap i j := congrArg (fun D : Matrix ι ι (Separated.Quotient F M) => D j i) (gram_swap (R := Separated.Quotient F M) A (H := H) hH)
  sense n hn ψ := by
    obtain ⟨he,hp,hv⟩ := hSense n hn ψ
    exact ⟨he,hp,hv,jet_reciprocity (F := F) (M := M) (A := A) (H := H) (U := U) (T := T) (value := value) hH hU hL hn ψ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Metric
end

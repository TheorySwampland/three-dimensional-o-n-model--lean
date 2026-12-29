module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Compose

/-! The two local conditional amplitude maps encode and decode the
same joint blocks. Each block can retain quantum coherence across its labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {A B C D I J U V : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]

def recordMatrix (u : U) (W : Matrix A I ℝ) : Matrix (A × U) I ℝ :=
  of fun z i => register u (W.col i) z

def registeredBlocks (L : U → Matrix A I ℝ) (R : V → Matrix C J ℝ)
    (H : U × V → Matrix (I × J) (I × J) ℝ) :
    Matrix ((A × U) × (C × V)) ((A × U) × (C × V)) ℝ :=
  ∑ u, ∑ v, (recordMatrix u (L u) ⊗ₖ recordMatrix v (R v)) * H (u,v) *
    (recordMatrix u (L u) ⊗ₖ recordMatrix v (R v))ᵀ

omit [Fintype A] [DecidableEq A] [DecidableEq I] in
private theorem sandwich_expansion (F : Matrix A I ℝ) (M : Matrix I I ℝ) :
    F * M * Fᵀ = ∑ i, ∑ j, M i j • vecMulVec (F.col i) (F.col j) := by
  ext u v
  simp only [Matrix.mul_apply, transpose_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change F u i * M i j * F v j = M i j * (F u i * F v j)
  ring

omit [Fintype A] [Fintype C] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq C]
  [DecidableEq I] [DecidableEq J] in
private theorem outer_tensor (L : Matrix A I ℝ) (R : Matrix C J ℝ) (i j : I × J) :
    vecMulVec ((L ⊗ₖ R).col i) ((L ⊗ₖ R).col j) =
      vecMulVec (L.col i.1) (L.col j.1) ⊗ₖ vecMulVec (R.col i.2) (R.col j.2) := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  simp only [kroneckerMap_apply, vecMulVec_apply, col_apply]
  exact mul_mul_mul_comm ..

omit [DecidableEq I] [DecidableEq J] in
private theorem map_tensor_sandwich (c : Channel A B) (d : Channel C D)
    {L : Matrix A I ℝ} {R : Matrix C J ℝ} {L' : Matrix B I ℝ} {R' : Matrix D J ℝ}
    (hL : ∀ i j, c.map (vecMulVec (L.col i) (L.col j)) = vecMulVec (L'.col i) (L'.col j))
    (hR : ∀ i j, d.map (vecMulVec (R.col i) (R.col j)) = vecMulVec (R'.col i) (R'.col j))
    (M : Matrix (I × J) (I × J) ℝ) :
    (c.tensor d).map ((L ⊗ₖ R) * M * (L ⊗ₖ R)ᵀ) = (L' ⊗ₖ R') * M * (L' ⊗ₖ R')ᵀ := by
  change (c.tensor d).mapLinear _ = _
  simp only [sandwich_expansion, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (M i j • ·) ?_
  change (c.tensor d).map _ = _
  rw [outer_tensor, outer_tensor, map_tensor, hL, hR]

omit [Fintype A] [Fintype I] [Fintype U] [DecidableEq A] [DecidableEq I] in
private theorem col_recordMatrix (u : U) (W : Matrix A I ℝ) (i : I) :
    (recordMatrix u W).col i = register u (W.col i) :=
  rfl

private theorem record_code [Nonempty A] [Nonempty I] [Nonempty U]
    (W : U → Matrix A I ℝ) (hW : ∀ u, W u * ((W u)ᵀ * W u) = W u) :
    ∃ (enc : Channel (A × U) (I × U)) (dec : Channel (I × U) (A × U)),
      ∀ (u : U) (i j : I),
        let L := recordMatrix u (W u)
        let P := recordMatrix u ((W u)ᵀ * W u)
        enc.map (vecMulVec (L.col i) (L.col j)) = vecMulVec (P.col i) (P.col j) ∧
          dec.map (vecMulVec (P.col i) (P.col j)) = vecMulVec (L.col i) (L.col j) := by
  have hWt (u : U) : (W u)ᵀ * (((W u)ᵀ)ᵀ * (W u)ᵀ) = (W u)ᵀ := by
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose (hW u)
  obtain ⟨enc,he⟩ := record_channel (fun u => (W u)ᵀ) id hWt
  obtain ⟨dec,hd⟩ := record_channel W id hW
  refine ⟨enc,dec,?_⟩
  intro u i j
  have henc (k : I) : (((W u)ᵀ)ᵀ * (W u)ᵀ) *ᵥ (W u).col k = (W u).col k := by
    rw [transpose_transpose, ← col_mul_eq_mulVec_col, Matrix.mul_assoc, hW u]
  have hdec (k : I) : ((W u)ᵀ * W u) *ᵥ ((W u)ᵀ * W u).col k = ((W u)ᵀ * W u).col k := by
    rw [← col_mul_eq_mulVec_col, Matrix.mul_assoc, hW u]
  constructor
  · simpa only [col_recordMatrix, ite_true, id_eq, col_mul_eq_mulVec_col] using
      he u u ((W u).col i) ((W u).col j) (henc i) (henc j)
  · simpa only [col_recordMatrix, ite_true, id_eq, ← col_mul_eq_mulVec_col, hW u] using
      hd u u (((W u)ᵀ * W u).col i) (((W u)ᵀ * W u).col j) (hdec i) (hdec j)

theorem pair_code [Nonempty A] [Nonempty C] [Nonempty I] [Nonempty J]
    [Nonempty U] [Nonempty V] (W : U → Matrix A I ℝ) (Z : V → Matrix C J ℝ)
    (hW : ∀ u, W u * ((W u)ᵀ * W u) = W u) (hZ : ∀ v, Z v * ((Z v)ᵀ * Z v) = Z v) :
    ∃ (ea : Channel (A × U) (I × U)) (eb : Channel (C × V) (J × V))
      (da : Channel (I × U) (A × U)) (db : Channel (J × V) (C × V)),
      ∀ H : U × V → Matrix (I × J) (I × J) ℝ,
        let ρ := registeredBlocks W Z H
        let τ := registeredBlocks (fun u => (W u)ᵀ * W u) (fun v => (Z v)ᵀ * Z v) H
        (ea.tensor eb).map ρ = τ ∧ (da.tensor db).map τ = ρ := by
  obtain ⟨ea,da,hA⟩ := record_code W hW
  obtain ⟨eb,db,hB⟩ := record_code Z hZ
  refine ⟨ea,eb,da,db,?_⟩
  intro H
  constructor
  · change (ea.tensor eb).mapLinear (registeredBlocks W Z H) = _
    simp only [registeredBlocks, map_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact map_tensor_sandwich ea eb (fun i j => (hA u i j).1) (fun i j => (hB v i j).1) _
  · change (da.tensor db).mapLinear (registeredBlocks _ _ H) = _
    simp only [registeredBlocks, map_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact map_tensor_sandwich da db (fun i j => (hA u i j).2) (fun i j => (hB v i j).2) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end

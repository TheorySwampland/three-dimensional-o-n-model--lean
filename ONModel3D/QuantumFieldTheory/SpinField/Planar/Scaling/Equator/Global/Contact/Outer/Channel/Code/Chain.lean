module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Core

/-! Chain errors through the common record and rename its finite coordinates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [DecidableEq D] [DecidableEq E] [DecidableEq F]

theorem close_via_records (e₁ : Channel A C) (e₂ : Channel B D)
    (d₁ : Channel C E) (d₂ : Channel D F)
    {ρ : Matrix (E × F) (E × F) ℝ} {σ : Matrix (A × B) (A × B) ℝ}
    {P Q : Matrix (C × D) (C × D) ℝ} {δ ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hdec : Close δ ρ ((d₁.tensor d₂).map P)) (hm : Close ε P Q)
    (henc : Close η Q ((e₁.tensor e₂).map σ)) :
    Close (δ + (ε + η)) ρ ((d₁.tensor d₂).map ((e₁.tensor e₂).map σ)) :=
  hdec.trans ((hm.trans henc).map (add_nonneg hε hη) (d₁.tensor d₂))

theorem map_tensor_equiv (e : A ≃ B) (f : C ≃ D) (M : Matrix (A × C) (A × C) ℝ) :
    ((ofEquiv e).tensor (ofEquiv f)).map M =
      Matrix.reindex (e.prodCongr f) (e.prodCongr f) M := by
  let P := (ofEquiv e).op (0 : Fin 1) ⊗ₖ (ofEquiv f).op (0 : Fin 1)
  change (∑ _ : Fin (Fintype.card (Fin 1 × Fin 1)), P * M * Pᵀ) = _
  have hn : Fintype.card (Fin 1 × Fin 1) = 1 := by simp
  rw [hn, Fin.sum_univ_one]
  have he : P = (ofEquiv (e.prodCongr f)).op (0 : Fin 1) := by
    ext ⟨b,d⟩ ⟨a,c⟩
    change (if b = e a then (1 : ℝ) else 0) * (if d = f c then 1 else 0) =
      if (b,d) = (e a,f c) then 1 else 0
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [he, ← map_ofEquiv]
  exact (Fin.sum_univ_one (fun i : Fin 1 =>
    (ofEquiv (e.prodCongr f)).op i * M * ((ofEquiv (e.prodCongr f)).op i)ᵀ)).symm

theorem finite_record (e₁ : Channel A C) (e₂ : Channel B D)
    (d₁ : Channel C E) (d₂ : Channel D F)
    {ρ : Matrix (E × F) (E × F) ℝ} {σ : Matrix (A × B) (A × B) ℝ} {δ : ℝ}
    (h : Close δ ρ ((d₁.tensor d₂).map ((e₁.tensor e₂).map σ))) :
    ∃ (enc₁ : Channel A (Fin (Fintype.card C))) (enc₂ : Channel B (Fin (Fintype.card D)))
      (dec₁ : Channel (Fin (Fintype.card C)) E) (dec₂ : Channel (Fin (Fintype.card D)) F),
      Close δ ρ ((dec₁.tensor dec₂).map ((enc₁.tensor enc₂).map σ)) := by
  let e := Fintype.equivFin C
  let f := Fintype.equivFin D
  refine ⟨(ofEquiv e).comp e₁,(ofEquiv f).comp e₂,d₁.comp (ofEquiv e.symm),
    d₂.comp (ofEquiv f.symm),?_⟩
  rw [map_tensor_comp, map_tensor_comp, map_tensor_equiv, map_tensor_equiv]
  have he (M : Matrix (C × D) (C × D) ℝ) :
      Matrix.reindex (e.symm.prodCongr f.symm) (e.symm.prodCongr f.symm)
        (Matrix.reindex (e.prodCongr f) (e.prodCongr f) M) = M := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp [Matrix.reindex_apply]
  rw [he]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end

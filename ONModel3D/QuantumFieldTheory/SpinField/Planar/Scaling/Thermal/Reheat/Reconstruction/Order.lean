module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Comparison

/-! It suffices to inspect one arrangement of the positive and negative
insertions in each even order. Rearranging the labels preserves both
the lattice charge and the full inversion weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Length (Band)
open UniqueCFT.Kelvin (positions)

variable {n m : ℕ} {s : Fin n → Bool} {t : Fin m → Bool}

def ends (m : ℕ) : Fin (m + m) → Bool :=
  Fin.append (fun _ => true) (fun _ => false)

theorem Balanced.arrange (hs : Balanced s) :
    ∃ (m : ℕ) (e : Fin (m+m) ≃ Fin n), s ∘ e = ends m := by
  let A (i : Fin n) := s i = true
  let m := Fintype.card {i // A i}
  let p : Fin m ≃ {i // A i} := (Fintype.equivFin _).symm
  let q : Fin m ≃ {i // ¬A i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    unfold m
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hs)
  let e := finSumFinEquiv.symm.trans ((Equiv.sumCongr p q).trans (Equiv.sumCompl A))
  refine ⟨m,e,?_⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply,e,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
      ends,Fin.append_left]
    exact (p j).property
  · simp only [Function.comp_apply,e,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
      ends,Fin.append_right]
    exact Bool.eq_false_iff.mpr (q j).property

theorem signed_reindex (e : Fin m ≃ Fin n) (he : s ∘ e = t)
    (b : ℕ → Band) (a z : ℕ → Spacing) (X : Config 2 n) (j : ℕ) :
    signed b a z t (X ∘ e) j = signed b a z s X j := by
  have hmn : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  rw [signed,signed,show (z j).val ^ m = (z j).val ^ n by rw [hmn]]
  apply congrArg (_ * ·)
  apply congrArg (NonGaussian.Bridge.Arm.readCharge _)
  rw [← he]
  unfold Heat.Sign.charge
  exact Fintype.prod_equiv e _ _ fun _ => rfl

theorem difference_reindex (e : Fin m ≃ Fin n) (he : s ∘ e = t)
    (b : ℕ → Band) (a z : ℕ → Spacing) (Δ : ℝ) (X : Config 2 n) :
    difference b a z Δ t (X ∘ e) = difference b a z Δ s X := by
  have hw : FirstZero.Ball.weight (-Δ) (X ∘ e) = FirstZero.Ball.weight (-Δ) X :=
    Fintype.prod_equiv e _ _ fun _ => rfl
  funext j
  rw [difference,difference,hw, signed_reindex e he]
  exact congrArg (fun x => signed b a z s X j - FirstZero.Ball.weight (-Δ) X * x)
    (signed_reindex e he b a z (positions X) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical

/-! The letter step has identity derivative at the origin. A
single calibrated test at order zero forces the actual unnormalized
period increment to vanish, before estimates on the visits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open MvPowerSeries Module Chart Terminal
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}
    {G : Table ι ℝ} {O : Observation ι α}

theorem Test.initial (u : Test F O hz G 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) (i j : ι) :
    O.seed (O.shift (O.row i) j) = 0 := by
  let ψ : QuotientRing ι F 0 →ₐ[ℝ] RealJet 0 :=
    (Algebra.ofId ℝ (RealJet 0)).comp (residue F 0 hz)
  obtain ⟨he,hk,_⟩ := u.sense 0 le_rfl ψ
  exact hk.initial he hd i j

variable {T : ℝ → Type} [∀ s, NormedAddCommGroup (T s)] [∀ s, NormedSpace ℝ (T s)]
    {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {o : ∀ s, T s} {J : B ≃L[ℝ] E} {P : ∀ s, T s → B →L[ℝ] E}
    {Y : ∀ r s, T s → B →L[ℝ] T r} {N : T 1 → B →L[ℝ] B} {b : Basis ι ℝ E}

theorem Test.origin (u : Test F (Canonical.observation o J P Y N b) hz G 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hp : P 1 (o 1) = J.toContinuousLinearMap) : N (o 1) = 0 := by
  have he (i j : ι) : Canonical.entry J P N b i j (o 1) = 0 :=
    (Canonical.first o J P Y N b i j).symm.trans (u.initial hd i j)
  let L := feedback J P N (o 1)
  have hL (j : ι) : L (b j) = 0 := by
    apply b.equivFunL.injective
    rw [map_zero]
    funext i
    exact Complex.ofReal_eq_zero.mp (he i j)
  have hl : L = 0 := by
    ext z
    exact DFunLike.congr_fun (b.ext (f₁ := L.toLinearMap) (f₂ := 0) hL) z
  have h₁ : J.symm.toContinuousLinearMap.comp J.toContinuousLinearMap = 1 := by
    ext z
    exact J.symm_apply_apply z
  have h₂ : back J (P 1 (o 1)) = J.symm.toContinuousLinearMap := by
    rw [hp,back,h₁,Ring.inverse_one]
    rfl
  ext z
  apply J.injective
  rw [zero_apply,map_zero]
  have hv : L (J z) = 0 := by rw [hl,zero_apply]
  unfold L feedback at hv
  rw [h₂,hp] at hv
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    J.symm_apply_apply] using hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

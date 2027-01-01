module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Quarter
import Mathlib.Tactic.Linarith

/-! The real and imaginary operator parts are orthogonal after
multiplying the second by i. Monotonicity therefore holds on complex
tests with the very same constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

open Complex (I)

theorem parts (h : Y ∈ B) :
    ∃ X Z : self B, Y = X.val + I • Z.val := by
  have hx : (realPart Y : H →L[ℂ] H) ∈ B := by
    rw [realPart_apply_coe,← Complex.coe_smul]
    exact B.toStarSubalgebra.smul_mem (add_mem h (star_mem h)) _
  have hz : (imaginaryPart Y : H →L[ℂ] H) ∈ B := by
    rw [imaginaryPart_apply_coe,← Complex.coe_smul]
    exact B.toStarSubalgebra.smul_mem
      (B.toStarSubalgebra.smul_mem (sub_mem h (star_mem h)) _) _
  exact ⟨⟨_,hx,(realPart Y).property.star_eq⟩,⟨_,hz,(imaginaryPart Y).property.star_eq⟩,
    (realPart_add_I_smul_imaginaryPart Y).symm⟩

theorem norm_parts (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (X Z : self B) (h : Y ∈ B) (he : Y = X.val + I • Z.val) :
    ‖map u v ⟨Y,h⟩‖^2 = ‖Row.quarter u v X‖^2 + ‖Row.quarter u v Z‖^2 := by
  have hm : (⟨Y,h⟩ : B.toStarSubalgebra) =
      ⟨X.val,X.property.1⟩ + I • (⟨Z.val,Z.property.1⟩ : B.toStarSubalgebra) :=
    Subtype.ext he
  rw [hm,map_add,map_smul,on_self,on_self,norm_add_sq (𝕜 := ℂ),inner_smul_right,
    norm_smul,Complex.norm_I,one_mul]
  have hi : (I * ⟪Row.quarter u v X,Row.quarter u v Z⟫_ℂ).re = 0 := by
    rw [Complex.I_mul_re,real,neg_zero]
  change _ + 2*(I * ⟪Row.quarter u v X,Row.quarter u v Z⟫_ℂ).re + _ = _
  rw [hi,mul_zero,add_zero]

theorem monotone (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (h : Y ∈ D) :
    ‖map u v ⟨Y,hi h⟩‖ ≤ ‖map r t ⟨Y,h⟩‖ := by
  obtain ⟨X,Z,he⟩ := parts h
  have hw (W : self D) :
      ‖Row.quarter u v ⟨W.val,hi W.property.1,W.property.2⟩‖^2 ≤ ‖Row.quarter r t W‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Pass.monotone hi r t u v W.property.1 W.property.2) 2
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_parts r t X Z h he,norm_parts u v
    ⟨X.val,hi X.property.1,X.property.2⟩ ⟨Z.val,hi Z.property.1,Z.property.2⟩ (hi h) he]
  exact add_le_add (hw X) (hw Z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Restriction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Drop

/-! An estimate against all smaller-algebra tests controls the
norm of the actual restricted vector. Successive restrictions agree
with direct restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

theorem size {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ Y ∈ D, ‖⟪Quarter.test r t Y (π/2),z⟫_ℂ‖ ≤ ‖Quarter.test r t Y (π/2)‖ * C) :
    ‖z‖ ≤ C := by
  have he (Y : D.toStarSubalgebra) :
      ‖(innerSL ℂ z).toLinearMap (map r t Y)‖ ≤ C * ‖map r t Y‖ := by
    rw [mul_comm]
    change ‖⟪z,map r t Y⟫_ℂ‖ ≤ _
    rw [← inner_conj_symm,Complex.norm_conj]
    exact hh _ (star_mem (show Y.val ∈ D from Y.property))
  obtain ⟨w,hw,h⟩ := extend (map r t) ((innerSL ℂ z).toLinearMap.comp (map r t)) hC he
  have hz : z = w := by
    apply unique (r := r) (t := t)
    intro Y hy
    have hl := h ⟨star Y,star_mem hy⟩
    change ⟪z,Quarter.test r t (star (star Y)) (π/2)⟫_ℂ =
      ⟪w,Quarter.test r t (star (star Y)) (π/2)⟫_ℂ at hl
    rwa [star_star] at hl
  exact hz.symm ▸ hw

theorem compose {M : VonNeumannAlgebra H} (hd : D ≤ M) (hi : M ≤ B)
    (r : Cyclic D Ω) (t : Cyclic D.commutant Ω) (i : Cyclic M Ω) (j : Cyclic M.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (x : H) :
    restrict hd r t i j (restrict hi i j u v x) = restrict (hd.trans hi) r t u v x := by
  refine Reads.unique (hi := hd.trans hi) ?_ (read _ r t u v x)
  intro Y hY
  exact (read hi i j u v x Y (hd hY)).trans (read hd r t i j _ Y hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end

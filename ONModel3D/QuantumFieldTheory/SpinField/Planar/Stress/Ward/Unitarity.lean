module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Zero

/-! The residual primary has dimension Δ+1 below the spin-one unitarity
bound. Its vanishing identifies the translation charge in every slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Critical.Interaction.Kernel 2}
    {Δ : ℝ} {n : ℕ} {x : Config 2 n}

theorem translation_at_center (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b : Fin 3)
    (hz : residualState hg i b = 0) :
    translation G (Fin.cons i l) 0 b 4 (Fin.cons 0 (inversion ∘ x)) =
      fderiv ℝ (fun z => G (n+1) (Fin.cons (.inl i) (.inl ∘ l))
        (Fin.cons z (inversion ∘ x))) 0 (axis b) := by
  have he := congrArg (fun v : Space G Δ => ⟪v, state G Δ l x⟫_ℝ) (sub_eq_zero.mp hz)
  rw [← flux_physical hg i l hx b, physical_translation, magneticGradient_inner hg i l b hx] at he
  let f (z : Point 2) := G (n+1) (Fin.cons (.inl i) (.inl ∘ l)) (Fin.cons z (inversion ∘ x))
  have hm : (fun z => magnet G Δ i l z x) = radialFactor Δ x • f := rfl
  rw [hm, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul] at he
  have hp : 0 < radialFactor Δ x := inv_pos.mpr (size_pos Δ hx)
  exact mul_left_cancel₀ hp.ne' he

theorem translation_of_leading (hl : Leading G K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hc : UnitControl G)
    (ht : HasStressThreePoint G Δ) (hk : UnitTwoPoint K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hb : BoundedOrbit G Δ) (hΔ : Δ < 1) : Translation G K := by
  refine translation_of_radial hg hG fun _ i l _ hx b => ?_
  have hv := weak_residual hl hg hc ht hk hG i
  have hz := hv.zero hg hb (by linarith) b
  exact translation_at_center hg i l hx b hz

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

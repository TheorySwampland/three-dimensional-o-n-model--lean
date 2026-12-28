module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

/-! All visible magnetic readings are smooth away from the center and
the magnetic diagonals. The proof only uses the conformality of the
magnetic reference kernel. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

variable {F : ScalarStressKernel 2 (Fin 2)} {c : Fixed.Part} {n : ℕ}
    {z : Config 2 n}

private def pull (t : ℝ) (z : Config 2 n) := inversion ∘ (t⁻¹ • z)

private theorem pull_smooth (ht : 0 < t) (hz : ∀ i, z i ≠ 0) :
    ContDiffAt ℝ ∞ (pull t) z := by
  refine contDiffAt_pi.mpr fun i => ?_
  have hs : ContDiffAt ℝ ∞ (fun w : Config 2 n => t⁻¹ • w i) z :=
    (show ContDiffAt ℝ ∞ (fun _ : Config 2 n => t⁻¹) z from contDiffAt_const).smul
      (contDiffAt_apply ℝ _ i z)
  exact (UniqueCFT.Kelvin.inv_smooth (smul_ne_zero (inv_pos.mpr ht).ne' (hz i))).comp z hs

private theorem pull_outer (ht : 0 < t) (hg : Good (pull t z)) (l : Fin n → Fin 2) :
    t • (hg.word l).outer = z := by
  funext i
  change t • inversion (inversion (t⁻¹ • z i)) = z i
  rw [inv_twice,smul_inv_smul₀ ht.ne']

theorem Visible.smooth (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hz : Function.Injective (Fixed.Gap.withCenter z)) :
    ContDiffAt ℝ ∞ (Fixed.Gap.target F c l) z := by
  obtain ⟨u,_,_,hu⟩ := hv
  obtain ⟨r,hr,hs⟩ := small_radius hz
  have hd : Function.Injective (r⁻¹ • z) := fun _ _ e =>
    (Fin.cons_injective_iff.mp hz).2 (smul_right_injective _ (inv_pos.mpr hr.1).ne' e)
  have hg : Good (pull r z) := (external l hd hs).good
  have hn := pull_smooth hr.1 (z := z)
    (fun i e => (Fin.cons_injective_iff.mp hz).1 ⟨i,e⟩)
  have hA : ContDiffAt ℝ ∞ (fun a : Config 2 n =>
      r ^ (-(n:ℝ)*Δ) * (∏ i, radius (a i) ^ (2 * Δ))) (pull r z) :=
    contDiffAt_const.mul (scale_smooth hg Δ Finset.univ)
  have hv : ContDiffAt ℝ ∞ (fun a : Config 2 n =>
      ⟪u r,(r ^ (-(n:ℝ)*Δ) * (∏ i, radius (a i) ^ (2 * Δ))) • state G Δ l a⟫_ℝ)
      (pull r z) := contDiffAt_const.inner ℝ (hA.smul (state_smooth hc l hg))
  refine (hv.comp z hn).congr_of_eventuallyEq ?_
  filter_upwards [hn.continuousAt.tendsto.eventually hg.eventually] with w hw
  have he := hu r hr (hw.word l)
  rw [pull_outer hr.1,radialVector,vector_eq_state] at he
  exact he.symm

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

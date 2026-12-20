module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar.Distribution
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Wick
import IsingI.Boundary

/-! The scalar Wick relation has a unique partner. A zero order of
the Schwinger family therefore has a zero partner at that order. At
every other order, linearity of the stated integral identity forces
integrability. Boundary uniqueness transfers the analytic growth bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.Foundation.Tube QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open scoped Topology

variable {n : ℕ} {R : WightmanFamily 2} {S : SchwingerFamily 2}

private theorem zero_boundary :
    HasBoundaryValue (fun _ : ComplexConfig 2 n => (0 : ℂ)) 0 := by
  intro f η _
  simp only [zero_mul,integral_zero,Pi.zero_apply]
  exact tendsto_const_nhds

private theorem zero_partner (hw : IsWickPair S R.W)
    (hu : ∀ V : NPointFamily 2, IsWickPair S V → V = R.W)
    (hs : ∀ f, S n f = 0) : R.W n = 0 := by
  let U : NPointFamily 2 := Function.update R.W n 0
  have hh : IsWickPair S U := by
    intro m
    by_cases hm : m = n
    · subst m
      rw [show U n = 0 from Function.update_self ..]
      exact ⟨fun _ => 0,differentiableOn_const _,zero_boundary,fun f => by simp [hs]⟩
    · rw [show U m = R.W m from Function.update_of_ne hm ..]
      exact hw m
  exact (congrFun (hu U hh).symm n).trans (Function.update_self ..)

private theorem wick_integrable {T : Test 2 n →L[ℂ] ℂ} {F : ComplexConfig 2 n → ℂ}
    (he : ∀ f : ZeroTest 2 n, T f.val = ∫ x, F (wickRotate x) * f.val x)
    (hg : ∃ g : ZeroTest 2 n, T g.val ≠ 0) (f : ZeroTest 2 n) :
    Integrable (fun x => F (wickRotate x) * f.val x) volume := by
  have hi (g : ZeroTest 2 n) (hne : T g.val ≠ 0) :
      Integrable (fun x => F (wickRotate x) * g.val x) volume := by
    by_contra h
    exact hne ((he g).trans (integral_undef h))
  by_cases h : T f.val = 0
  · obtain ⟨g,hg⟩ := hg
    have hsum : T (f + g).val ≠ 0 := by
      change T (f.val + g.val) ≠ 0
      rwa [map_add,h,zero_add]
    apply ((hi (f+g) hsum).sub (hi g hg)).congr
    filter_upwards with x
    change F (wickRotate x) * (f.val x + g.val x) - F (wickRotate x) * g.val x = _
    rw [mul_add,add_sub_cancel_right]
  · exact hi f h

theorem wick {M : MomentFamily 1} (he : ∀ n l (f : ZeroTest 2 n), S n f = M n l f.val)
    (hw : IsWickPair S R.W) (hu : ∀ V : NPointFamily 2, IsWickPair S V → V = R.W) :
    IsJointWickPair M (W R) := by
  intro n l
  by_cases hs : ∀ f, S n f = 0
  · refine ⟨fun _ => 0,differentiableOn_const _,?_,?_,?_⟩
    · exact fun _ _ _ => ⟨1,0,one_pos,fun _ _ _ => by simp⟩
    · change HasBoundaryValue _ (R.W n)
      rw [zero_partner hw hu hs]
      exact zero_boundary
    · intro f
      simp [← he n l f,hs]
  · obtain ⟨F,hF,hb,hW⟩ := hw n
    obtain ⟨G,hG,hg,hb'⟩ := R.analytic n
    refine ⟨F,hF,?_,hb,?_⟩
    · intro K hK hsub
      obtain ⟨C,p,hC,hp⟩ := hg K hK hsub
      refine ⟨C,p,hC,fun x y hy => ?_⟩
      rw [IsingI.eq_of_boundary_eq hF hG hb hb' _
        (IsingI.approach_mem_forwardTube (hsub hy) one_pos x)]
      exact hp x y hy
    · have htest (g : ZeroTest 2 n) : M n l g.val = ∫ x, F (wickRotate x) * g.val x :=
        (he n l g).symm.trans (hW g)
      obtain ⟨g,hg⟩ := not_forall.mp hs
      exact fun f => ⟨wick_integrable htest ⟨g,(he n l g) ▸ hg⟩ f,htest f⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Action

/-! Restrict the physical tensor laws and magnetic exchange to
the pair of axis insertions used in the flux identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)

variable {F : Entries}

private theorem axis_ne_zero {r : ℝ} (hr : 0 < r) : axisPoint r ≠ 0 := by
  intro he
  exact hr.ne' (by simpa [axisPoint] using congrFun he 0)

theorem TensorLaw.pair_law (h : TensorLaw F)
    (ht : ∀ i j, Sphere.Translates (fun n l y x => F n l y i j x))
    (hd : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
      Function.Injective (Fin.cons x y) → ∀ i j, ContDiffAt ℝ 1 (F n l y i j) x)
    (r : ℝ) (hr : 0 < r) : PairLaw F r := by
  let y : Config 2 2 := ![0,axisPoint r]
  have hy : Function.Injective y := Matrix.injective_pair_iff_ne.mpr (axis_ne_zero hr).symm
  have hsep {z : Point 2} (hz : z ≠ 0) (hp : z ≠ axisPoint r) :
      Function.Injective (Fin.cons z y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
    rintro ⟨i,he⟩
    fin_cases i
    · exact hz he.symm
    · exact hp he.symm
  refine ⟨fun z hz hp => hd (fun _ => 0) y z (hsep hz hp),
    fun z hz hp => h.trace (fun _ => 0) y z (hsep hz hp), ?_⟩
  intro O hO x d z hz hp i j
  have hinv : Function.LeftInverse O.transpose.mulVec O.mulVec := fun p => by
    rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  have hi : Function.Injective (Fin.cons (O.mulVec z) (O.mulVec ∘ y)) := by
    have he : Fin.cons (O.mulVec z) (O.mulVec ∘ y) = O.mulVec ∘ Fin.cons z y := by
      funext k
      cases k using Fin.cases <;> rfl
    rw [he]
    exact hinv.injective.comp (hsep hz hp)
  have he := ht i j (fun _ => 0) (O.mulVec ∘ y) (O.mulVec z) hi (-O.mulVec x + d)
  have hb := h.turns (fun _ => 0) y z (hsep hz hp) O hO i j
  simp only [Matrix.mulVec_sub]
  simpa only [sub_eq_add_neg, add_assoc, Function.comp_apply, y, pairTensor]
    using he.trans hb

theorem pair_swap (hs : ∀ u v z : Point 2, u ≠ v → z ≠ u → z ≠ v → ∀ i j,
    F 2 (fun _ => 0) ![u,v] i j z = F 2 (fun _ => 0) ![v,u] i j z)
    (r : ℝ) (hr : 0 < r) : PairSwap F r := by
  intro z hz hp i j
  exact hs (axisPoint r) 0 z (axis_ne_zero hr) hp hz i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end

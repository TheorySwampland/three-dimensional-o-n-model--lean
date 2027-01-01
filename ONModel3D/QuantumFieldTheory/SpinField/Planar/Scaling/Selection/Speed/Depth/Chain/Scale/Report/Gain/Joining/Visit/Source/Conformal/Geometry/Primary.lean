module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Geometry.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Primary

/-! Translation and the measured inversion give every orthogonal matrix through the spatial reflection factorization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Kelvin

open Critical.Interaction (Kernel Conformal)
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion reflection)
open Stress.Geometry (radius_pos radius_sq radius_mulVec reflection_apply reflection_orthogonal)
open Stress.Insertion.Radial (inv_twice inv_injective inv_radius inv_ne)
open Current.SpinOne (inversion_radius inversion_sub)
open Recovery.Letter.Restart.Symmetry (point)
open scoped Classical

variable {n : ℕ} {δ : ℝ} {K : Kernel 2} {x : Config 2 n} {b y : Point 2}
open Finset

variable {c : Fin n → Fin 2}

open QFTInfra.CFT.ScalarStressKernel (transform)
open Stress (Tensor magneticExtension magneticExtension_spin magneticExtension_tensor)
open Stress.Fixed.Construction (primary_iff_translation_inversion)

theorem Moves.translates (h : Moves K δ) :
    Stress.Fixed.Construction.Mirror.Translates (magneticExtension K) := by
  intro n l x hx b
  unfold magneticExtension
  split
  · rfl
  exact h.translate _ hx b

theorem Moves.inverts (h : Moves K δ) :
    Stress.Fixed.Construction.Mirror.Inverts (magneticExtension K) δ := by
  intro n l x hx h₀
  by_cases hl : ∃ i A, l i = .inr A
  · obtain ⟨i,A,hi⟩ := hl
    rw [magneticExtension_tensor K hi,Pi.zero_apply,mul_zero]
    let R := reflection (x i)
    exact congrFun (magneticExtension_tensor K
      (l := fun j => transform (reflection (x j)) (l j))
      (i := i) (A := R * A * R.transpose) (by rw [hi]; rfl)) _
  let c := Sum.elim id (fun _ : Tensor => (0 : Fin 2)) ∘ l
  have he : l = Sum.inl ∘ c := by
    funext i
    unfold c
    simp only [Function.comp_apply]
    cases hi : l i with
    | inl _ => rfl
    | inr A => exact (hl ⟨i,A,hi⟩).elim
  rw [he,magneticExtension_spin]
  change magneticExtension K n (.inl ∘ c) _ = _
  rw [magneticExtension_spin]
  exact h.invert c hx h₀

theorem Moves.conformal (h : Moves K δ) : Conformal K δ := by
  have hp := primary_iff_translation_inversion.mpr ⟨h.translates,h.inverts⟩
  intro n c x hx
  change Fin n → Fin 2 at c
  refine ⟨?_,h.invert c hx⟩
  intro U b r hU hr
  have he := (hp n (.inl ∘ c) x hx).1 U b r hU hr
  change magneticExtension K n (.inl ∘ c) _ =
    r ^ (-(∑ _ : Fin n, δ)) * magneticExtension K n (.inl ∘ c) x at he
  rw [magneticExtension_spin,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← neg_mul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Kelvin
end

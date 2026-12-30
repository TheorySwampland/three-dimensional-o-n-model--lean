module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Split

/-! One chain and one common leading scalar suffice for every observation of the same local state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Letter.Period.Magnetic
open Short (lens lens_val)
open Slot (shrinkBy)
open Letter.Period.Magnetic.Germ (WeakBound)

variable {J : Type} [CommRing J] [Algebra ℝ J] {L : Space J →ₗ[J] J}
    {γ : ℝ} {h : J} {B : Spacing}

variable {P : Fin 2 → Space J →ₗ[J] J} {x : Fin 2 → Space J} {d : J}

variable {κ : Type} {a : Chain κ J (Space J)}

/-- Radial propagation and admissibility of the detector rows. -/
structure Radial (L : Space J →ₗ[J] J) (B : Spacing) (a : Chain κ J (Space J)) : Prop where
  step : a.T = radial J B
  detector : ∀ i, a.detector i ∈ outside L

theorem reduction (ha : Radial L B a) (hx : Color L B P x d) (hb : Balanced L)
    (t : Short.Leading (moment L) B γ h) (he : Expands (algebraMap ℝ J γ * h)) :
    ∃ b : J, ∀ i : Fin 2, ∀ O ∈ outside L, ∃ w p,
      Split ((a.weighted (algebraMap ℝ J γ)).record (x i) O) (algebraMap ℝ J γ * h) w p
        (fun n => γ^n • O ((radial J B^n) (x i))) (b * O (phi J i)) := by
  obtain ⟨b,hb⟩ := hx.scalar hb t he
  refine ⟨b,fun i O hO => ?_⟩
  have hh (V : Space J →ₗ[J] J) (hV : V ∈ outside L) :
      Asymptotic a.T γ h (x i) (b • phi J i) V := by
    rw [ha.step]
    exact hb i V hV
  have hs := Chain.split (a := a) (fun j => hh _ (ha.detector j)) (hh O hO)
  simp only [Chain.read,ha.step,map_smul,smul_eq_mul] at hs
  exact ⟨_,_,hs⟩

omit [Algebra ℝ J] in
theorem Color.normal (hx : Color L B P x d) (b : J) (i : Fin 2) :
    d * (b * P i (phi J i)) = b := by
  rw [mul_left_comm,hx.normalize,ite_eq_left rfl,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end

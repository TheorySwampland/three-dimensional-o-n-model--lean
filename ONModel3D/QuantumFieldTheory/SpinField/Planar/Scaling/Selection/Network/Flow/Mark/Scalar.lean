module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Unique

/-! The odd expansion uses a single scalar for both colors, even after previously marked exterior words are integrated out. -/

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

theorem Color.scalar (a : Color L B P x d) (hb : Balanced L)
    (t : Short.Leading (moment L) B γ h) (he : Expands (algebraMap ℝ J γ * h)) :
    ∃ b : J, ∀ i, ∀ O ∈ outside L, Asymptotic (radial J B) γ h (x i) (b • phi J i) O := by
  choose c hc using fun i => (a.localWord i).cluster hb t
  let b := d * P 0 (magnet J (c 0))
  have ho (i j : Fin 2) (hj : j ≠ i) : P j (magnet J (c i)) = 0 := by
    have h₀ : Asymptotic (radial J B) γ h 0 0 (P j) := Asymptotic.input_zero
    rw [← map_zero (P j)]
    exact (hc i _ (a.exterior j)).equal h₀ he (fun n =>
      by rw [a.off j i hj,map_zero,map_zero])
  have hd (i : Fin 2) : P i (magnet J (c i)) = P 0 (magnet J (c 0)) :=
    (hc i _ (a.exterior i)).equal (hc 0 _ (a.exterior 0)) he (a.equal i 0)
  refine ⟨b,fun i O hO => ?_⟩
  have hz : magnet J (c i) = b • phi J i :=
    (a.reconstruct (ho i)).trans (congrArg (fun r => (d*r) • phi J i) (hd i))
  rw [← hz]
  exact hc i O hO

omit [Algebra ℝ J] in
theorem Color.restore (a : Color L B P x d) (b : J) (i : Fin 2) :
    d * P i (b • phi J i) = b := by
  rw [map_smul,smul_eq_mul,mul_left_comm,a.normalize,ite_eq_left rfl,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end

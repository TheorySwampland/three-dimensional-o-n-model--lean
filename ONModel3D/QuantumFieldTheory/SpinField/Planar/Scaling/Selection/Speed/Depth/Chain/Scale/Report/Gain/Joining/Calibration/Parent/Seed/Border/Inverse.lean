module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Sampled

/-! The actual bordered matrix intertwines the band action and the signed action. Its inverse does so even without assuming invertibility away from the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Finset Network Network.Flow
open Slot (Block)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] {m : ℕ}
    {T : Block κ} {π : Equiv.Perm (Fin m)} {σ : Fin m → ℝ}

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {P : κ × κ → ℝ} {B : κ × Fin m → ℝ} {N : Fin m → κ → ℝ}

def arrange (P : κ × κ → ℝ) (B : κ × Fin m → ℝ) (N : Fin m → κ → ℝ) :
    Block (κ ⊕ Fin m) :=
  border N (bounded (Sum.elim P B))

theorem top (y : (κ ⊕ Fin m) → ℝ) (i : κ) :
    arrange P B N y (.inl i) =
      y (.inl i) - times P (fun j => y (.inl j)) i + ∑ a, B (i,a) * y (.inr a) := by
  simp only [arrange,border_upper,bounded_finite,Sum.elim_inl,Sum.elim_inr,times]

theorem bottom (y : (κ ⊕ Fin m) → ℝ) (a : Fin m) :
    arrange P B N y (.inr a) = ∑ j, N a j * y (.inl j) :=
  border_lower ..

theorem block_commute (ho : Orthogonal T) (hs : ∀ j, σ j * σ j = 1)
    (hP : Crosses T P) (hB : Covariant T π σ (fun a i => B (i,a)))
    (hN : Covariant T π σ N) :
    Commute (outside T π σ) (arrange P B N) := by
  refine ContinuousLinearMap.ext fun y => funext fun i => ?_
  change outside T π σ (arrange P B N y) i = arrange P B N (outside T π σ y) i
  cases i with
  | inr a =>
    obtain ⟨b,rfl⟩ := π.surjective a
    rw [outside_right,bottom,bottom]
    exact (lower ho hs hN (fun i => y (.inl i)) b).symm
  | inl i =>
    let a := fun j => y (Sum.inl j)
    let c := fun j => ∑ b, B (j,b) * y (.inr b)
    have he : (fun j => arrange P B N y (.inl j)) = a - times P a + c :=
      funext (top y)
    rw [outside_left,he,map_add,map_sub,hP a,Pi.add_apply,Pi.sub_apply,top]
    exact congrArg (_ + ·) (upper hB y i)

theorem inverse_commute (ho : Orthogonal T) (hs : ∀ j, σ j * σ j = 1)
    (hP : Crosses T P) (hB : Covariant T π σ (fun a i => B (i,a)))
    (hN : Covariant T π σ N) :
    Commute (outside T π σ) ((arrange P B N)⁻¹ʳ) :=
  Turn.inverse_commutes (block_commute ho hs hP hB hN)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end

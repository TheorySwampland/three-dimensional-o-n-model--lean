module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Geometric.Isolation

/-! Build a formal flow in the algebra of scalar observations. An
invariant ideal of observations vanishing on the original arc remains
zero on the whole surface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank

open PowerSeries Selection.Terminal Selection.Projection
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι α : Type} [CommRing α] [Algebra ℂ α]

structure ObservationAlgebra (T : Observation ι α) where
  seed : α →ₐ[ℂ] ℂ
  field : ι → Derivation ℂ α α
  initial : ∀ z, seed z = T.seed z
  shift : ∀ z i, field i z = T.shift z i

variable {T : Observation ι α} (H : ObservationAlgebra T) [Fintype ι]

def Includes (T : Observation ι α) : Prop :=
  ∀ p : Formal ι, Conv p → ∃ z, ∀ a : Arc ι, IsLocalHom a → T.lift a z = a p

include H in
theorem lift_hom (a : Arc ι) :
    ∃ φ : α →ₐ[ℂ] Series, ∀ z, φ z = T.lift a z := by
  refine trajectory_hom H.seed H.field (fun i => derivative (a (MvPowerSeries.X i)))
    (T.lift a) (fun z => ((T.controlled a).1 z).trans (H.initial z).symm) ?_
  intro z
  simp only [H.shift]
  exact (T.controlled a).2 z

variable (φ : α →ₐ[ℂ] Series) (D : Derivation ℂ α α)

private def entryFlow (z : α) : ℕ → Series
  | 0 => φ z
  | n+1 => C ((n:ℂ)+1)⁻¹ * entryFlow (D z) n

theorem flow (hi : ∀ z, φ z = 0 → φ (D z) = 0) :
    ∃ Y : α →ₐ[ℂ] Plane, (∀ z, constantCoeff (Y z) = φ z) ∧
      (∀ z, derivative (Y z) = Y (D z)) ∧
      ∀ z, φ z = 0 → Y z = 0 := by
  have : CharZero Series := charZero_of_injective_ringHom (PowerSeries.C (R := ℂ)).injective
  let y (z : α) : Plane := PowerSeries.mk (entryFlow φ D z)
  have h0 (z) : constantCoeff (y z) = φ z := by
    rw [show y z = PowerSeries.mk _ from rfl,constantCoeff_mk,entryFlow]
  have hd (z) : derivative (y z) = y (D z) := by
    apply PowerSeries.ext
    intro n
    unfold y
    rw [coeff_derivative,coeff_mk,entryFlow,coeff_mk,mul_right_comm,
      show (n:Series)+1 = C ((n:ℂ)+1) by rw [map_add,map_natCast,map_one],
      ← map_mul,inv_mul_cancel₀,map_one,one_mul]
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  obtain ⟨Y,hY⟩ := trajectory_hom φ (fun _ : Unit => D) (fun _ => 1) y h0
    (by intro z; simp only [hd,mul_one,Fintype.sum_unique])
  refine ⟨Y,fun z => by rw [hY,h0],fun z => by rw [hY,hd,hY],fun z hz => ?_⟩
  rw [hY]
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  unfold y
  rw [coeff_mk]
  induction n generalizing z with
  | zero => exact hz
  | succ n ih => rw [entryFlow,ih _ (hi _ hz),mul_zero]

def transport (u : ι → α) : Derivation ℂ α α :=
  ∑ i, u i • H.field i

theorem transport_apply (u : ι → α) (z : α) :
    transport H u z = ∑ i, u i * T.shift z i := by
  let L : Derivation ℂ α α →+ α := { toFun := fun A => A z, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change L (∑ i, u i • H.field i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← H.shift]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank
end

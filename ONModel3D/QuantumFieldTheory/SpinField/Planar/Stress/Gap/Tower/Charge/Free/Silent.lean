module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Factor

/-! # Vanishing of collision coefficients from a radial norm limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} {m : ℕ} {a : Fin m → Space} {V : Point 2 → Point 2}

local notation "p₀" => basis 2
open WardFlux.Single (localAction)
open Gap.Free.Reading (place labels correl injective_motion)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : Gap.Free.Multipole.Jet.Section P.carrier H}
    {x y : P.carrier} {d : ℝ} {i : Fin m} {u : Space}

open Gap.Free.Physical (Realized)

theorem silent (F : Realization P Δ B) (l : Fin m → Fin 2)
    (hp : F.action.Primary d x) (hq : F.action.Primary d y)
    (ha : Function.Injective a) (hφ : Realized F (l i) φ)
    (hv : ∀ u : Space, ‖u‖ = 1 →
      Tendsto (fun t : ℝ => t * ‖φ.val x (t • u).ofLp‖) (𝓝[>] 0) (𝓝 0)) :
    Gap.Free.Multipole.Silent (fun u => value F l x y (translated a (-a i + u))) := by
  intro j hj _ f hf _ u hu
  apply tendsto_nhds_unique (hf u hu)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hi : translated a (-a i) i = 0 := add_neg_cancel _
  have hb : Function.Injective (translated a (-a i)) := fun _ _ he => ha (add_right_cancel he)
  have ht := ray_limit F l hp hq hb hi hφ hu (hv u hu)
  have hd : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [pow_succ,mul_assoc,translated_add,mul_zero] using (hd.pow j).mul ht

theorem collision (F : Realization P Δ B) (hp : F.action.Primary d x)
    (h : ∀ c : Fin 2, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (ψ : Gap.Free.Multipole.Jet.Section P.carrier V), Realized F c ψ ∧
      ∀ u : Space, ‖u‖ = 1 →
        Tendsto (fun t : ℝ => t * ‖ψ.val x (t • u).ofLp‖) (𝓝[>] 0) (𝓝 0)) :
    CollisionTest F x := by
  intro m l a ha _ i
  obtain ⟨V,_,_,ψ,hψ,hv⟩ := h (l i)
  exact silent F l hp (reflected_primary F hp) ha.injective hψ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end

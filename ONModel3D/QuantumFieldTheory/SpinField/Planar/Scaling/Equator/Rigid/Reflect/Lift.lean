module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Charge
import Mathlib.Data.List.OfFn

/-! Preserve the finite charge expansion and the reordering of its
slots at every separated configuration on the given sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Stress.Fusion.Charge (signs coefficient)
open Stress.Fusion.Cartesian (group_perm)
open Stress.Fusion.Odd (coeff)
open scoped Topology

variable {ν : State} {n : ℕ} {K : Kernel 2} {x : Config 2 n}
    {A : ℕ → Kernel 2} {d : ℕ → ℝ} {u : ℕ → ℕ} {Δ : ℝ}

theorem bijective (b : Fin n → Bool) : Function.Bijective (order b) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · apply List.nodup_ofFn.mp
    rw [order, List.ofFn_fin_append, List.ofFn_get, List.ofFn_get]
    exact (group_perm id b true).nodup_iff.mp (List.nodup_ofFn.mpr Function.injective_id)
  simp only [Fintype.card_fin, count b]

theorem weight_order (Δ : ℝ) (x : Config 2 n) (b : Fin n → Bool) :
    FirstZero.Ball.weight Δ (x ∘ order b) = FirstZero.Ball.weight Δ x :=
  (Equiv.ofBijective (order b) (bijective b)).prod_comp
    (fun i => Interaction.radius (x i) ^ (2 * Δ))

variable (ha : Along A d u K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ j, LatticeWord ν (A j))

include ha

theorem Along.charge (b : Fin n → Bool) (hx : Function.Injective x) :
    Tendsto (fun j => channel (A (u j)) b x) atTop (𝓝 (channel K b x)) :=
  tendsto_finsetSum _ fun l _ => (ha.2 n l x hx).const_mul (coefficient b l)

include hν hw

theorem Along.expand (l : Fin n → Fin 2) (hx : Function.Injective x) :
    K n l x = ∑ b : Fin n → Bool, (coeff l b).re * channel K b x :=
  tendsto_nhds_unique_of_eventuallyEq (ha.2 n l x hx)
    (tendsto_finsetSum _ fun b _ => (ha.charge b hx).const_mul (coeff l b).re)
    (Eventually.of_forall fun j => (hw (u j)).expand hν l x)

theorem Along.sort (b : Fin n → Bool) (hx : Function.Injective x) :
    channel K b x =
      channel K (signs (plus b).length (minus b).length) (x ∘ order b) :=
  tendsto_nhds_unique_of_eventuallyEq (ha.charge b hx)
    (ha.charge _ (hx.comp (bijective b).1)) (Eventually.of_forall fun j => (hw (u j)).sort hν b x)

theorem Along.unbalanced {b : Fin n → Bool} (hb : (plus b).length ≠ (minus b).length)
    (hx : Function.Injective x) : channel K b x = 0 :=
  tendsto_nhds_unique_of_eventuallyEq (ha.charge b hx) tendsto_const_nhds
    (Eventually.of_forall fun j => (hw (u j)).unbalanced hν hb x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

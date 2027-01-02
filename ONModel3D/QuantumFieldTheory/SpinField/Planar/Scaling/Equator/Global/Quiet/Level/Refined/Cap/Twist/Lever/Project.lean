module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Value
import Mathlib.Tactic.Linarith

/-! A real two-state estimate for a test approximating the
magnetic projection bounds its full projected norm. The error
constant may depend on the fixed pair of meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Filtered (real)
open scoped InnerProductSpace ComplexConjugate Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x y z w : H} {K : Submodule ℂ H} {U : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {hi : D ≤ B} {a c : ℝ}

local notation "J" => modularConjugation (standard u v)
local notation "L" => Nest.restrict hi r t u v
local notation "C" => Scalar.center Ω U

open Set

structure Represents (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (F : H → ℝ) (w : H) :
    Prop where
  closed : w ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure
  read : ∀ x z, Quarter.Pairs u v x z 1 → ‖x‖ = 1 → F x = (⟪w,z⟫_ℂ).re

def Checks (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (K : Submodule ℂ H)
    (F : H → ℝ) (a c : ℝ) : Prop :=
  ∀ y ∈ K, ∀ {x z : Bool → H} (b : Bool → ℝ),
    (∀ i, Quarter.Pairs u v (x i) (z i) 1) → (∀ i, ‖x i‖ = 1) →
      |∑ i, b i * F (x i)| ≤ a*‖y‖ + c*‖Signal.total b z - real (modularConjugation (standard u v)) y‖

variable {F G : H → ℝ}

theorem Represents.sub (h : Represents u v F w) (g : Represents u v G z) :
    Represents u v (fun x => F x - G x) (w-z) :=
  ⟨(LinearMap.range (Row.quarter u v)).topologicalClosure.sub_mem h.closed g.closed,
    fun x a hp hx => by rw [inner_sub_left,Complex.sub_re,h.read _ _ hp hx,g.read _ _ hp hx]⟩

theorem Represents.real (h : Represents u v F w) : (J).act w = w := by
  refine closure_minimal ?_ (isClosed_eq (J).act.continuous continuous_id) h.closed
  rintro _ ⟨X,rfl⟩
  exact (Cross.star_test u v X.property.1).symm.trans
    (congrArg (fun A => Quarter.test u v A (π/2)) X.property.2)

theorem Checks.read (h : Checks u v K F a c) (hΩ : ‖Ω‖ = 1) (g : Represents u v F w)
    (hy : y ∈ K) : |(⟪w,y⟫_ℂ).re| ≤ a * ‖y‖ := by
  let S := {z : H | |(⟪w,z⟫_ℂ).re| ≤ a*‖y‖ + c*‖z - real J y‖}
  have hs : IsClosed S :=
    isClosed_le (Complex.continuous_re.comp (continuous_const.inner continuous_id)).abs
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).norm))
  have hi : Set.range (Row.quarter u v) ⊆ S := by
    rintro _ ⟨X,rfl⟩
    obtain ⟨x,z,b,hp,hx,hb⟩ := test u v hΩ X
    have ht := h y hy b hp hx
    rw [Signal.pair b (fun i => g.read _ _ (hp i) (hx i)),hb] at ht
    exact ht
  have hx : real J y ∈ S := closure_minimal hi hs (Filtered.dense u v (Filtered.fixed J y))
  change |(⟪w,real J y⟫_ℂ).re| ≤ _ at hx
  simpa only [Filtered.real_inner g.real,Complex.ofReal_re,sub_self,norm_zero,mul_zero,add_zero] using hx

theorem Checks.bound [K.HasOrthogonalProjection] (h : Checks u v K F a c)
    (hΩ : ‖Ω‖ = 1) (ha : 0 ≤ a) (g : Represents u v F w) : ‖K.starProjection w‖ ≤ a := by
  by_cases hz : K.starProjection w = 0
  · rwa [hz,norm_zero]
  have hy := K.starProjection_apply_mem w
  have ht := h.read hΩ g hy
  rw [← Quest.tested hy w,show (⟪K.starProjection w,K.starProjection w⟫_ℂ).re = ‖K.starProjection w‖^2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _,abs_of_nonneg (sq_nonneg _),sq] at ht
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever
end

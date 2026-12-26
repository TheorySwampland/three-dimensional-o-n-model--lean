module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Phase
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Character
import Mathlib.Tactic

/-! The determinant expansion with the translation phase of the finite square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N L : ℕ+} {r : ℕ} {τ : Momentum → ℂ}

def translation (y : Square L) (k : Momentum) : ℂ := Copy.phase (Copy.reduce L k) y

theorem translation_zero (y : Square L) : translation y 0 = 1 := by
  rw [translation, Copy.phase_symm]
  have h : Copy.reduce L 0 = 0 := by ext i; simp [Copy.reduce]
  rw [h, AddChar.map_zero_eq_one]

theorem translation_add (y : Square L) (u v : Momentum) :
    translation y (u + v) = translation y u * translation y v := by
  have h : Copy.reduce L (u + v) = Copy.reduce L u + Copy.reduce L v := by
    ext i
    simp [Copy.reduce]
  simp only [translation, h, Copy.phase_symm _ y, AddChar.map_add_eq_mul]

theorem translation_norm (y : Square L) (k : Momentum) : ‖translation y k‖ = 1 :=
  Copy.phase_norm _ _

theorem translation_origin (L : ℕ+) : translation (0 : Square L) = fun _ => 1 :=
  funext fun _ => AddChar.map_zero_eq_one _

theorem translation_sum (hr : 0 < r) (y : Square L) (g : H N) :
    HasSum (fun a => (Real.exp (-(r : ℝ) * frequency a) : ℂ) *
      Copy.phase (Copy.reduce L (totalMomentum a)) y * character a g) (partition r (translation y) g) :=
  phase_sum hr (translation_zero y) (translation_add y) (translation_norm y) g

theorem continuous_translation (N : ℕ+) (hr : 0 < r) (y : Square L) :
    Continuous (partition (N := N) r (translation y)) :=
  continuous_partition hr (translation_zero y) (translation_add y) (translation_norm y) N

theorem uniform {X : Type} (hr : 0 < r) (τ : X → Momentum → ℂ)
    (h₀ : ∀ x, τ x 0 = 1) (ha : ∀ x u v, τ x (u + v) = τ x u * τ x v)
    (hn : ∀ x u, ‖τ x u‖ = 1) (g : X → H N) :
    TendstoUniformly (fun s x => ∑ a ∈ s, weight r (τ x) a * character a (g x))
      (fun x => partition r (τ x) (g x)) atTop := by
  have h : (fun x => partition r (τ x) (g x)) =
      fun x => ∑' a, weight r (τ x) a * character a (g x) :=
    funext fun x => (phase_sum hr (h₀ x) (ha x) (hn x) (g x)).tsum_eq.symm
  rw [h]
  exact tendstoUniformly_tsum (Energy.summable N.val hr) fun a x => phase_bound (hn x) r a (g x)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end

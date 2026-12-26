module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Collision.Continuity

/-! Transfer the same-sign collision law from the continuum windows
to the point kernel. Each configuration is separated before taking
the collision limit. No comparison of same-sign gaps is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Critical Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {b : ℕ → ℝ} {x y : Point 2}

theorem collision_uniform (h : Input ν S z μ Δ) (hb : CollisionLaw μ Δ b) (k : ℕ)
    (hxy : x ≠ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X Y : Fin k → Point 2, Function.Injective (Sum.elim X Y) →
      (∀ i, dist (X i) x < δ) → (∀ i, dist (Y i) y < δ) →
      dist (kernel ν z X Y) (b k * powerKernel Δ x y ^ k) < ε :=
  kernel_uniform_of_windows h (x := fun _ => x) (y := fun _ => y) (hb k x y hxy) hε

theorem collision (h : Input ν S z μ Δ) (hb : CollisionLaw μ Δ b) (k : ℕ)
    (hxy : x ≠ y) {α : Type*} {L : Filter α} {X Y : α → Fin k → Point 2}
    (hi : ∀ᶠ a in L, Function.Injective (Sum.elim (X a) (Y a)))
    (hX : ∀ i, Tendsto (fun a => X a i) L (𝓝 x))
    (hY : ∀ i, Tendsto (fun a => Y a i) L (𝓝 y)) :
    Tendsto (fun a => kernel ν z (X a) (Y a)) L (𝓝 (b k * powerKernel Δ x y ^ k)) :=
  tendsto_kernel_of_windows h (x := fun _ => x) (y := fun _ => y) (hb k x y hxy) hi hX hY

theorem collision_seq (h : Input ν S z μ Δ) (hb : CollisionLaw μ Δ b) (k : ℕ)
    (hxy : x ≠ y) {X Y : ℕ → Fin k → Point 2}
    (hi : ∀ n, Function.Injective (Sum.elim (X n) (Y n)))
    (hX : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 x))
    (hY : ∀ i, Tendsto (fun n => Y n i) atTop (𝓝 y)) :
    Tendsto (fun n => kernel ν z (X n) (Y n)) atTop (𝓝 (b k * powerKernel Δ x y ^ k)) :=
  collision h hb k hxy (Eventually.of_forall hi) hX hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

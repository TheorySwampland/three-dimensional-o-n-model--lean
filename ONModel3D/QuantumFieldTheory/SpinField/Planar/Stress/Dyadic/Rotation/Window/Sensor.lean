module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Walk

/-! # Windows with independent centers, frames, lengths and spin labels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (Window embed)

/-- Positions and lengths are specified in lattice coordinates. -/
structure Sensor where
  length : ℝ
  frame : SpinGroup 3
  height : ℝ
  center : Point 2
  label : Fin 2

namespace Sensor

variable (S : Sensor) (W : Window) {ν : Law} {k R N : ℝ}

structure Valid (R N : ℝ) : Prop where
  lower : R ≤ 2 * S.length
  upper : S.length ≤ 2 * R
  height : S.height ≤ 2
  center : ‖S.center‖ ≤ R * (Real.exp N / 10)

def move (g : SpinGroup 3) (v : Point 2) : Sensor :=
  { S with frame := g * S.frame, center := turn g S.center + v }

/-- This sum is finite. The formula avoids requiring a common cutoff
when an arbitrary rigid motion is applied to the whole table. -/
def signal (ν : Law) (k : ℝ) : Observable := fun σ =>
  ∑' x, W.weight ν k S.length S.frame S.height S.center none x * (σ x).val S.label

theorem signal_eq {r : ℕ}
    (h : ∀ x, W.weight ν k S.length S.frame S.height S.center none x ≠ 0 → x ∈ box r) :
    S.signal W ν k = W.channel ν r k S.length S.frame S.height S.center none S.label :=
  funext fun σ => (W.channel_eq_tsum h S.label σ).symm

theorem exists_cutoff (ν : Law) (hk : 4 ≤ k) (hℓ : 4 ≤ S.length) :
    ∃ r : ℕ, ∀ x, W.weight ν k S.length S.frame S.height S.center none x ≠ 0 → x ∈ box r := by
  refine ⟨⌈S.length / 2 + ‖S.center‖⌉₊, fun x hx => ?_⟩
  rw [mem_box_norm, ← Grid.norm_embed]
  exact (norm_le_norm_sub_add _ S.center).trans
    ((add_le_add (W.weight_support hk hℓ hx) le_rfl).trans (Nat.le_ceil _))

theorem controlled (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ k)
    (hℓ : 4 ≤ S.length) (hu : S.height ≤ 2) :
    Posterior.Controlled ν (Signal.rate (27 * W.price k ^ 2)) (max 2 (27 * W.price k ^ 2))
      (S.signal W ν k) := by
  obtain ⟨r, hr⟩ := S.exists_cutoff W ν hk hℓ
  rw [S.signal_eq W hr]
  exact W.controlled_channel hν hk hℓ hu (Or.inl rfl) _ _ _ _

theorem continuous_signal (ν : Law) (hk : 4 ≤ k) (hℓ : 4 ≤ S.length) :
    Continuous (S.signal W ν k) := by
  obtain ⟨r, hr⟩ := S.exists_cutoff W ν hk hℓ
  rw [S.signal_eq W hr]
  exact Signal.continuous_field _ _ _

theorem signal_shift (ν : Law) (k : ℝ) (g : SpinGroup 3) (v : Point 2)
    (u : Site) (σ : SpinConfiguration 2) :
    (S.move g (v - embed u)).signal W ν k (Posterior.shift u σ) =
      (S.move g v).signal W ν k σ := by
  simp only [signal, move, ← add_sub_assoc, W.weight_translate]
  exact (Equiv.addLeft u).tsum_eq (fun x =>
    W.weight ν k S.length (g * S.frame) S.height (turn g S.center + v) none x *
      (σ x).val S.label)

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end

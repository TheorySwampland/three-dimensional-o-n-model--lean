module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel

/-! # Changing the root cell of a report -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

theorem embed_add (u v : Site) : embed (u + v) = embed u + embed v := by
  ext i
  simp [embed]

theorem embed_neg (u : Site) : embed (-u) = -embed u := by
  ext i
  simp [embed]

namespace Window

variable (W : Window) {ν : Law} {r r' : ℕ} {k ℓ a : ℝ} {g : SpinGroup 3} {z : Point 2}
    {b : Option Posterior.Axis} {u : Site}

theorem weight_translate (ν : Law) (k ℓ : ℝ) (g : SpinGroup 3) (a : ℝ) (z : Point 2)
    (b : Option Posterior.Axis) (u v : Site) :
    W.weight ν k ℓ g a (z - embed u) b v = W.weight ν k ℓ g a z b (u + v) := by
  have hx (t : Point 2) : embed v + t - (z - embed u) = embed (u + v) + t - z := by
    rw [embed_add]
    abel
  simp only [weight, hx]

theorem channel_eq_tsum (h : ∀ v, W.weight ν k ℓ g a z b v ≠ 0 → v ∈ box r)
    (j : Fin 2) (σ : SpinConfiguration 2) :
    W.channel ν r k ℓ g a z b j σ =
      ∑' v : Site, W.weight ν k ℓ g a z b v * (σ v).val j := by
  symm
  refine tsum_eq_sum fun v hv => ?_
  rw [not_ne_iff.mp (mt (h v) hv), zero_mul]

theorem channel_translate (h : ∀ v, W.weight ν k ℓ g a z b v ≠ 0 → v ∈ box r)
    (h' : ∀ v, W.weight ν k ℓ g a (z - embed u) b v ≠ 0 → v ∈ box r')
    (j : Fin 2) (σ : SpinConfiguration 2) :
    W.channel ν r' k ℓ g a (z - embed u) b j (moveSpin u σ) =
      W.channel ν r k ℓ g a z b j σ := by
  rw [W.channel_eq_tsum h', W.channel_eq_tsum h]
  simp only [W.weight_translate, moveSpin]
  exact (Equiv.addLeft u).tsum_eq (fun v => W.weight ν k ℓ g a z b v * (σ v).val j)

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end

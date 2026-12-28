module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build

/-! The integrated lattice-cell signals, including all velocity
channels, have diameter at most the nominal spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

variable {L : ℕ} {k ℓ : ℝ}

theorem Local.of_support {f : Observable} {A : Set Site} (hf : DependsOn f A)
    {z : Point 2} (h : ∀ x ∈ A, ‖Grid.embed x - z‖ ≤ ℓ / 2)
    (hle : ℓ ≤ width L) : Local L f := by
  refine ⟨A,hf,?_⟩
  intro x hx y hy
  rw [← Grid.norm_embed,Grid.embed_sub]
  have hd := norm_sub_le_norm_sub_add_norm_sub (Grid.embed x) z (Grid.embed y)
  rw [norm_sub_rev z] at hd
  linarith only [hd,h _ hx,h _ hy,hle]

theorem local_channel (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hle : ℓ ≤ width L)
    (g : SpinGroup 3) (u : ℝ) (z : Point 2) (b : Option Posterior.Axis) (i : Fin 2) :
    Local L (W.channel ν r k ℓ g u z b i) := by
  let A : Set Site := {x | W.weight ν k ℓ g u z b x ≠ 0}
  refine Local.of_support (A := A) ?_ (z := z) (fun _ hx => W.weight_support hk hℓ hx) hle
  intro σ τ he
  unfold Grid.Window.channel Signal.field
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : W.weight ν k ℓ g u z b x = 0
  · rw [hx,zero_mul,zero_mul]
  rw [he x hx]

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end

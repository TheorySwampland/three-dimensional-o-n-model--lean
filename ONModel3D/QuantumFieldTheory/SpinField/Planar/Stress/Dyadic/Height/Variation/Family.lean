module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Spin

/-! # Comparing rows of the physical grid after the refresh

The same finite supports are valid for every assignment of height
coefficients. Only the choice of old row determines which comparison
is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open NonGaussian Posterior Height.Distance Height.Endpoint
open Chain.Table (boundaryDistance)

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Sample)
    (k : Label) (a : Bool)

theorem family_boundary (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (S : Finset Label) (x : Profile) (i : ↥S) (b : Axis) {A : Finset Site}
    (ha : N.footprint r ω i ⊆ A) :
    let X := N.family W ν r ω k a S
    boundaryDistance ν r (X.signal x) (X.velocity x) i b ≤ tv ν (X.signal x) A (cubeWall r) := by
  intro X
  have hi := N.family_support W ν r ω k a S i x
  refine Height.Variation.boundary_le hν hr (X.signal_measurable x)
    (X.velocity_measurable x) ?_ i b ?_ ?_ ?_
  · rintro ⟨j,c⟩ σ τ he
    exact (N.family_support W ν r ω k a S j x).1 c fun z hz =>
      he z (N.mem_footprint.mp hz).1
  · exact fun c _ _ he => hi.2 b c fun z hz => he z (N.mem_footprint.mp hz).1
  · exact fun c _ _ he => hi.1 c fun z hz => he z (ha hz)
  · exact fun c _ _ he => hi.2 b c fun z hz => he z (ha hz)

def rowDistance (x : Profile) : ↥(N.patch ω k) → Axis → ℝ :=
  distance ν r (N.insertEquiv ω k)
    (N.family W ν r ω k a (insert k (N.patch ω k))) (N.family W ν r ω k a (N.patch ω k)) x

theorem row_wall (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (x : Profile) (j : ↥(N.patch ω k)) (b : Axis) {A : Finset Site}
    (ha : N.footprint r ω j ⊆ A) :
    N.rowDistance W ν r ω k a x j b ≤
      tv ν ((N.family W ν r ω k a (insert k (N.patch ω k))).signal x) A (cubeWall r) +
      tv ν ((N.family W ν r ω k a (N.patch ω k)).signal x) A (cubeWall r) := by
  have hu := N.family_boundary W ν r ω k a hν hr (insert k (N.patch ω k)) x
    (N.insertEquiv ω k (some j)) b ha
  have hv := N.family_boundary W ν r ω k a hν hr (N.patch ω k) x j b ha
  exact (min_le_right _ _).trans (add_le_add hu hv)

theorem row_erase (x : Profile) (j : ↥(N.patch ω k)) (b : Axis) {A B : Finset Site}
    (ha : N.footprint r ω j ⊆ A) (hb : N.footprint r ω k ⊆ B) :
    N.rowDistance W ν r ω k a x j b ≤
      tv ν ((N.family W ν r ω k a (N.patch ω k)).signal x) A B := by
  let X := N.family W ν r ω k a (insert k (N.patch ω k))
  let Y := N.family W ν r ω k a (N.patch ω k)
  have hj := N.family_support W ν r ω k a (N.patch ω k) j x
  have hk := N.family_support W ν r ω k a (insert k (N.patch ω k)) (N.insertEquiv ω k none) x
  refine (min_le_left _ _).trans (Height.Variation.erase_le ν (N.insertEquiv ω k)
    (X.signal_measurable x) (X.velocity_measurable x) (Y.signal_measurable x)
    (Y.velocity_measurable x) (fun _ _ => rfl) j b (fun _ => rfl) ?_ ?_ ?_)
  · exact fun c _ _ he => hj.1 c fun z hz => he z (ha hz)
  · exact fun c _ _ he => hj.2 b c fun z hz => he z (ha hz)
  · exact fun c _ _ he => hk.1 c fun z hz => he z (hb hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end

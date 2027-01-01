module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus

/-! Keep the unmasked ordinary word separate from the table at a marked shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open scoped Matrix Classical

namespace Annulus

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Frame κ) (N : Tuning κ) (Z₀ Z : Family → J) (I : Family → Point 2 → J)
    (q e m : J) (D : Matrix κ κ J)

def Contact (t : Rooted) : Prop :=
  ∀ n, near F N Z₀ I e m t n = masked F N Z I q m t n +
    ∑ j ∈ Finset.range n, ∑ i, stem F N Z q t j i *
      (D *ᵥ input F N Z₀ I e m t.2.2 (n-(j+1))) i

def Remote (t : Hulled) : Prop :=
  ∀ n, far F N I t n = wrapped F N I t n +
    ∑ j ∈ Finset.range n, ∑ i,
      (D *ᵥ crown F Z t j) i * output F N I (n-(j+1)) i

def socket (F : Frame κ) (k : Fin F.ends.count) : Hulled :=
  (F.lowWord k,resize F.ratio Frame.unit)

def Unit : Prop :=
  ∀ k n, total (outer F N n) (I (F.lowWord k)) =
    total (outer F N n) (I (F.core' k (Frame.unit,n))) +
      ∑ j ∈ Finset.range n, ∑ i,
        (D *ᵥ crown F Z (socket F k) j) i * output F N I (n-(j+1)) i

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end

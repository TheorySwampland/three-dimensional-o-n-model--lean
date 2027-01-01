module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Output

/-! The vacuum propagates as a fixed row while the integrated field picks up the observed tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open scoped Matrix Classical

namespace Annulus

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {Z₀ Z : Family → J} {I : Family → Point 2 → J}
    {q e m : J} {D P : Matrix κ κ J}
    {v : κ → J} {A : Hulled → κ → J}
    {t : Hulled} {m : J} {f : Fin F.ends.count → J}

variable (hp : Kernel F Z 1 D P)
    (h : ∀ k l n, Z (F.bridge k l (n+1)) =
      Z (join (F.lowWord l) (F.crown k (socket F l,n))))
    (ha : ∀ k i, Sums (fun n => crown F Z (socket F k) n i) (A (socket F k) i))

include hp h ha

theorem same (hv : ∀ k, f k = (outputRow F f ᵥ* D) ⬝ᵥ A (socket F k)) :
    (outputRow F f ᵥ* D) ᵥ* P = outputRow F f ᵥ* D := by
  rw [Kernel.outgoing h hp ha]
  exact congrArg (fun y => outputRow F y ᵥ* D) (funext fun k => (hv k).symm)

theorem difference {a : Fin F.ends.count → J}
    (hv : ∀ k, f k = a k + (outputRow F f ᵥ* D) ⬝ᵥ A (socket F k)) :
    outputRow F f ᵥ* D = outputRow F a ᵥ* D + (outputRow F f ᵥ* D) ᵥ* P := by
  rw [Kernel.outgoing h hp ha,← Matrix.add_vecMul]
  refine congrArg (· ᵥ* D) ?_
  funext i
  rw [Pi.add_apply,outputRow,outputRow,outputRow,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_add,hv k]

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end

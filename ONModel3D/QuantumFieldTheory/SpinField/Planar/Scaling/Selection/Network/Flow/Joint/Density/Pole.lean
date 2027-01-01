module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Block

/-! Vacuum subtraction removes the extra column in the far system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Matrix
open scoped Matrix Classical

namespace Block

variable {κ J : Type} [Fintype κ] [DecidableEq κ] [CommRing J]
    {P : Matrix κ κ J} {B : Matrix κ (Fin 1) J} {N : Matrix (Fin 1) κ J}
    {K : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) J}
    {v z L L₀ : κ → J}

theorem remote (hk : K * bordered P B N = 1)
    (hv : v ᵥ* P = v) (hb : (v ᵥ* B) 0 = 1) (hz : v ⬝ᵥ z = 0) :
    top K *ᵥ z - P *ᵥ (top K *ᵥ z) = z := by
  have h := equation hk z
  have h' := congrArg (fun x => v ⬝ᵥ x) h
  change v ⬝ᵥ (_ + B *ᵥ (solve K z ∘ Sum.inr)) = v ⬝ᵥ z at h'
  rw [dotProduct_add,dotProduct_sub,dotProduct_mulVec v P,hv,sub_self,zero_add,
    dotProduct_mulVec,hz] at h'
  have hs : solve K z ∘ Sum.inr = 0 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi,Pi.zero_apply]
    simpa only [dotProduct,Fin.sum_univ_one,hb,one_mul] using h'
  rwa [hs,mulVec_zero,add_zero] at h

theorem remote_read (hk : K * bordered P B N = 1)
    (hv : v ᵥ* P = v) (hb : (v ᵥ* B) 0 = 1) (hz : v ⬝ᵥ z = 0)
    (hL : L = L₀ + L ᵥ* P) : L ⬝ᵥ z = L₀ ⬝ᵥ (top K *ᵥ z) := by
  calc
    _ = L ⬝ᵥ (top K *ᵥ z - P *ᵥ (top K *ᵥ z)) := by rw [remote hk hv hb hz]
    _ = _ := by
      rw [dotProduct_sub,dotProduct_mulVec L P,← sub_dotProduct]
      exact congrArg (· ⬝ᵥ (top K *ᵥ z)) (sub_eq_iff_eq_add.mpr hL)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end

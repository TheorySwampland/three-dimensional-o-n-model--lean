module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Block

/-! The contact solution changes by the measured homogeneous mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Matrix
open scoped Matrix Classical

namespace Block

variable {κ ι J : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] [CommRing J]
    {P : Matrix κ κ J} {B : Matrix κ ι J} {N : Matrix ι κ J}
    {K : Matrix (κ ⊕ ι) (κ ⊕ ι) J}
    {w r u : κ → J} {y : ι → J} {δ : J}

theorem local_read (hk : K * bordered P B N = 1)
    (hw : P *ᵥ w = w)
    (hr : r = u - B *ᵥ y + P *ᵥ r)
    (hn : N *ᵥ r = δ • (N *ᵥ w)) :
    solve K u = Sum.elim (r - δ • w) y := by
  apply recover hk
  · rw [mulVec_sub,mulVec_smul,hw,sub_sub_sub_cancel_right,
      sub_eq_iff_eq_add.mpr hr,sub_add_cancel]
  · rw [mulVec_sub,mulVec_smul,hn,sub_self]

theorem local_shift (hk : K * bordered P B N = 1)
    (hw : P *ᵥ w = w)
    (hr : r = u - B *ᵥ y + P *ᵥ r)
    (hn : N *ᵥ r = δ • (N *ᵥ w)) (g : κ → J) :
    g ⬝ᵥ (top K *ᵥ u) = g ⬝ᵥ r - δ * (g ⬝ᵥ w) := by
  rw [← top_apply,local_read hk hw hr hn]
  change g ⬝ᵥ (r - δ • w) = _
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end

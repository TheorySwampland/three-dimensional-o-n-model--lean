module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Transport.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Domain comparison of the transverse response

First transport the small graph with zero couplings on all unused edges.
The comparison on a fixed graph then increases the couplings and the two
fields. Disjointness is required only for the enlarged fields.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics NonGaussian
open Directional (adjacent)

theorem cross_mono_embedding {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    {u v : E → V} {p q : F → W} (j : V ↪ W) (k : E ↪ F)
    (hedge : ∀ e, s(p (k e), q (k e)) = s(j (u e), j (v e)))
    {J : E → ℝ} {J' : F → ℝ} {a b : V → ℝ} {a' b' : W → ℝ}
    (hJ : 0 ≤ J) (hJ' : 0 ≤ J') (hcost : ∀ e, J e ≤ J' (k e))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hdis : ∀ x, a' x * b' x = 0)
    (hle : ∀ x, a x ≤ a' (j x)) (hle' : ∀ x, b x ≤ b' (j x)) :
    cross u v J a b ≤ cross p q J' a' b' := by
  rw [Transport.cross_embedding j k hedge]
  exact cross_mono p q (Transport.zeroExtend_nonneg k hJ) (Transport.zeroExtend_le k hJ' hcost)
    (Transport.zeroExtend_nonneg j ha) (Transport.zeroExtend_nonneg j hb)
    (Transport.zeroExtend_le j ha' hle) (Transport.zeroExtend_le j hb' hle') hdis

variable {D Ω : Finset Site}

/-- It suffices to preserve adjacency in the forward direction. -/
theorem latticeCross_mono_embedding (j : ↥D ↪ ↥Ω)
    (hedges : ∀ x y : ↥D, y.val ∈ adjacent x.val → (j y).val ∈ adjacent (j x).val)
    {a b : ↥D → ℝ} {a' b' : ↥Ω → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hdis : ∀ x, a' x * b' x = 0)
    (hle : ∀ x, a x ≤ a' (j x)) (hle' : ∀ x, b x ≤ b' (j x)) :
    latticeCross D a b ≤ latticeCross Ω a' b' := by
  obtain ⟨k,hk⟩ := Transport.bond_embedding j hedges
  exact cross_mono_embedding j k hk (fun _ => NonGaussian.Threshold.betaChi_pos.le)
    (fun _ => NonGaussian.Threshold.betaChi_pos.le) (fun _ => le_rfl) ha hb ha' hb' hdis hle hle'

theorem latticeCross_mono (h : D ⊆ Ω) {a b : ↥D → ℝ} {a' b' : ↥Ω → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hdis : ∀ x, a' x * b' x = 0)
    (hle : ∀ x : ↥D, a x ≤ a' ⟨x.val,h x.property⟩)
    (hle' : ∀ x : ↥D, b x ≤ b' ⟨x.val,h x.property⟩) :
    latticeCross D a b ≤ latticeCross Ω a' b' := by
  let j : ↥D ↪ ↥Ω := ⟨fun x => ⟨x.val,h x.property⟩, fun _ _ he => Subtype.ext
    (congrArg (Subtype.val : ↥Ω → Site) he)⟩
  exact latticeCross_mono_embedding j (fun _ _ hxy => hxy) ha hb ha' hb' hdis hle hle'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end

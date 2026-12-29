module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Quarter

/-! Weak translation derivatives transform along the axes
of the physical rotation. The pairing is tested on finite
point words before using density in the radial space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

open Real
open Recovery.Letter.Restart.Symmetry (Signed point matrix matrix_point)

variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    {x y z : space Q Δ} {a b : Fin 3} {r : ℝ}

theorem transformed (h : i ≠ j) (hx : x ∈ fixed s ho)
    (hy : Lowers a x y) (hz : Lowers b x z)
    (hr : (planeFrame i j (-(π/2))).mulVec (axis a) = r • axis b) :
    turn (magneticExtension (normalizedKernel Q)) Δ i j (-(π/2)) y = r • z := by
  let L := action s ho (quarter i j,1)
  let M := planeFrame i j (-(π/2))
  have hm : M.transpose * M = 1 := plane_orthogonal h _
  let G := magneticExtension (normalizedKernel Q)
  have hl (w : space Q Δ) : L w = spatial G Δ M w := action_quarter s ho h w
  rw [← action_quarter s ho h]
  apply L.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply inner_vector_ext
  intro w
  let u := (w.good.spatial hm).word w.label
  have hV : L (vector G Δ w) = vector G Δ u := by
    rw [hl,spatial_vector s.geometry.conformal hm,shifted,state,dite_eq_left (w.good.spatial hm)]
  have hD : L (Word.P G Δ a w) = r • Word.P G Δ b u := by
    rw [hl,Word.P,spatial_translate s.geometry.conformal hm w.label w.good]
    change fderiv ℝ (state G Δ w.label) (M.mulVec ∘ w.point)
      (fun _ => M.mulVec (axis a)) = _
    have he : (fun _ : Fin w.length => M.mulVec (axis a)) = r • translation w.length b :=
      funext fun _ => hr
    rw [he,map_smul]
    rfl
  have hL : L x = x := (mem_fixed s ho).mp hx _
  change ⟪y,vector G Δ w⟫ = ⟪L.symm (r • z),vector G Δ w⟫
  rw [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,hV,
    real_inner_smul_left,hz.vector,hy.vector]
  have he := L.inner_map_map x (Word.P G Δ a w)
  rw [hL,hD,real_inner_smul_right] at he
  exact he.symm

theorem quarter_lower (h : i ≠ j) (hx : x ∈ fixed s ho)
    (hy : Lowers i x y) (hz : Lowers j x z) :
    turn (magneticExtension (normalizedKernel Q)) Δ i j (-(π/2)) y = z ∧
    turn (magneticExtension (normalizedKernel Q)) Δ i j (-(π/2)) z = -y := by
  have h₁ := transformed s ho h hx hy hz (r := 1) (by rw [frame_left h,one_smul])
  have h₂ := transformed s ho h hx hz hy (r := -1) (by rw [frame_right h,neg_one_smul])
  rw [one_smul] at h₁
  rw [neg_one_smul] at h₂
  exact ⟨h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end

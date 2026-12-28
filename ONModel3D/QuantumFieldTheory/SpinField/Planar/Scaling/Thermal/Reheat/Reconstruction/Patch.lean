module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Sparse
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial

/-! A single nonempty open patch away from the pole suffices. Center
a dilation at the radius of any point of the patch. In the new units
that point is fixed by inversion, so the intersection with the
inverted patch is nonempty and open. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open Length (Band)
open UniqueCFT.Kelvin (inv_smooth)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {Δ : ℝ} {V : Set (Point 2)}

theorem Realization.conformal_of_ratio_patch (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (ho : IsOpen V)
    (hne : V.Nonempty) (hz : 0 ∉ V) (he : Reconstruction.RatioTest S P V) :
    Conformal (componentKernel P) Δ := by
  obtain ⟨p,hp⟩ := hne
  let r := Interaction.radius p
  have hr : 0 < r := radius_pos (fun e => hz (e ▸ hp))
  let U := {x : Point 2 | r • x ∈ V}
  have hu : IsOpen U := ho.preimage (show Continuous (fun x : Point 2 => r • x) from
    by fun_prop)
  have h0 : 0 ∉ U := fun hzero => hz (by simpa only [U,Set.mem_ofPred_eq,smul_zero] using hzero)
  let q := r⁻¹ • p
  have hq : q ∈ U := by
    change r • (r⁻¹ • p) ∈ V
    rwa [smul_inv_smul₀ hr.ne']
  have hfix : UniqueCFT.Kelvin.inv q = q := by
    have hv : Interaction.radius q = 1 :=
      (show Interaction.radius q = r⁻¹ * r from
        OrderedPhase.Flat.radius_smul (inv_nonneg.mpr hr.le) p).trans (inv_mul_cancel₀ hr.ne')
    change (Interaction.radius q ^ 2)⁻¹ • q = q
    simp only [hv,one_pow,inv_one,one_smul]
  let W := U ∩ UniqueCFT.Kelvin.inv ⁻¹' U
  have hw : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hx0 : x ≠ 0 := fun e => h0 (e ▸ hx.1)
    exact inter_mem (hu.mem_nhds hx.1)
      ((inv_smooth hx0).continuousAt (hu.mem_nhds hx.2))
  have hw' : W.Nonempty := ⟨q,hq,show UniqueCFT.Kelvin.inv q ∈ U from hfix.symm ▸ hq⟩
  have hm : Set.MapsTo UniqueCFT.Kelvin.inv W W := by
    intro x hx
    exact ⟨hx.2,show UniqueCFT.Kelvin.inv (UniqueCFT.Kelvin.inv x) ∈ U by
      rw [UniqueCFT.Kelvin.inv_inv]; exact hx.1⟩
  refine h.conformal_of_ratios hS hs hw hw' (fun hh => h0 hh.1) hm ?_
  intro m h1 X hi hx
  exact he.dilate h hS hs hr hz m h1 X hi (fun i => (hx i).1)

theorem Realization.conformal_of_sparse_patch (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (hΔ : 0 < Δ)
    (ho : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V) (he : Reconstruction.Sparse S P V) :
    Conformal (componentKernel P) Δ :=
  h.conformal_of_ratio_patch hS hs ho hne hz (he.ratioTest h hS hs hΔ ho hne hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

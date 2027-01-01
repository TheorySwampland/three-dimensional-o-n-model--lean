module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Stable

/-! The calibrated dual can be used after an arbitrary transport
of the two lists. Test the input against the transported rear list,
reconstruct at the unit sphere, then transport the result. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reflection

open Finset Network Network.Flow Network.Flow.Mark
open Calibration.Symmetry.Cube (Spatial spatial Coherent spatial_cancel)
open scoped Classical

variable {κ : Type} [Fintype κ] {b : Book κ} {F : Frame κ}
  {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
  (he : F.ends = b.ends) (hc : Coherent b) (hD : ∀ y, gram F L (D y) = y)
  {s : Spatial} (hL : ∀ x, L (spatial s x) = L x)
  {A B : Space ℝ →ₐ[ℝ] Space ℝ} (ht : ∀ x, spatial s (A x) = B (spatial s x))

local notation "U" => b.front ℝ Frame.unit
local notation "V" => b.rear ℝ Frame.unit

private theorem columns (u v : κ → Space ℝ) (x : Space ℝ)
    (T : Space ℝ →ₐ[ℝ] Space ℝ) :
    strips L D (T ∘ u) (T ∘ v) x = T (fill u (D (fun i => L (T (v i) * x)))) := by
  rw [strips,fill_apply,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,Book.apply_entry]; rfl

include he in
private theorem pairing (a : κ → ℝ) (j : κ) :
    L ((V) j * fill (U) a) = gram F L a j := by
  rw [Book.rear_unit L he,show (U) = column F ℝ from funext (Book.front_unit he)]
  rfl

include hc hL ht in
private theorem rear {x u : Space ℝ}
    (hu : ∀ i, L ((V) i * u) = L (A ((V) i) * x)) (j : κ) :
    L ((V) j * spatial s u) = L (B ((V) j) * spatial s x) := by
  obtain ⟨a,ha⟩ := hc.rear s⁻¹ j
  rw [← spatial_cancel s ((V) j),← ht,← map_mul,← map_mul,hL,hL,← ha]
  simp only [fill_apply,map_sum,map_smul,sum_mul,smul_mul_assoc,hu]

include he hc hD hL ht in
set_option maxHeartbeats 800000 in
theorem intertwine (x : Space ℝ) :
    spatial s (strips L D (A ∘ (U)) (A ∘ (V)) x) =
      strips L D (B ∘ (U)) (B ∘ (V)) (spatial s x) := by
  let y := fun i => L (A ((V) i) * x)
  let z := fun i => L (B ((V) i) * spatial s x)
  let u := fill (U) (D y)
  have hu (i : κ) : L ((V) i * u) = y i := by
    rw [show u = fill (U) (D y) from rfl,pairing he,hD]
  have hs : spatial s u ∈ LinearMap.range (fill (J := ℝ) (U)) := by
    rw [show u = fill (U) (D y) from rfl,fill_apply,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hc.front s i)
  obtain ⟨a,ha⟩ := hs
  have hga : gram F L a = z := by
    funext i
    rw [← pairing he,ha]
    exact rear hc hL ht hu i
  have hi := LinearMap.injective_iff_surjective.mpr
    (show Function.Surjective (gram F L) from fun w => ⟨D w,hD w⟩)
  have hd : a = D z := hi (hga.trans (hD z).symm)
  rw [columns,columns,ht]
  exact congrArg B (ha.symm.trans (congrArg (fill (U)) hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reflection
end

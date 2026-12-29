module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Seam.Sites.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Seam.Error

/-! The finite two-reference estimate applies in any ambient digit set
containing the sites of the original reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam.Sites

open MeasureTheory Matrix UniqueCFT.Entropy Loop.Time.Light
open Plane (block Bit)
open Plane.Bridge (Config)
open Entry (Head Rim head observe)
open Recovery.Block.Variation (cell)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem ambient_coordinates {L D : Finset Bit} (h : L ⊆ D)
    {E : Type} [Fintype E] [DecidableEq E] (e : Pattern L ≃ E) (M : Matrix E E ℂ) :
    let f := (Mutual.subsetSplit h).trans (e.prodCongr (Equiv.refl (Pattern (D \ L))))
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.symm).conjStarAlgEquiv (Wave.rows (Pattern (D \ L)) M) =
      Wave.onRegion h (Matrix.reindex e.symm e.symm M) :=
  Wave.conjugate_reindex _ _

set_option maxHeartbeats 500000 in
theorem vacuum_error (ν : ProbabilityMeasure Config) {B A P : Finset Sweep.Site}
    (hBA : B ⊆ A) (hAP : A ⊆ P) (k : ℕ) {D : Finset Bit} (hD : block k P ⊆ D)
    {I : Type} [Fintype I] [DecidableEq I] (a : Head A P k → I) :
    let p := siteTable ν hBA hAP k (D \ block k P)
    let b := siteLabel hBA k a
    ‖Wave.onRegion hD (referenceAt ν (hBA.trans hAP) k) (vacuumAt ν D) -
      Wave.onRegion hD (referenceAt ν hAP k) (vacuumAt ν D)‖ ^ 2 ≤
      8 * tvError p b + 2 * Fintype.card I * forecastError p b := by
  let p := siteTable ν hBA hAP k (D \ block k P)
  let e := coordinates hBA hAP k
  let f := (Mutual.subsetSplit hD).trans (e.prodCongr (Equiv.refl (Pattern (D \ block k P))))
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.symm
  let v := Wave.embed (p.map fun x => (Real.sqrt x : ℂ))
  have hv : L v = vacuumAt ν D := by
    ext w
    change (Real.sqrt (p (f w).1 (f w).2) : ℂ) =
      (Real.sqrt (UniqueCFT.Entropy.weight (Plane.data ν) w) : ℂ)
    have hw : p (f w).1 (f w).2 = UniqueCFT.Entropy.weight (Plane.data ν) w := by
      rw [← joint_digits ν hAP hD w]
      change ν.toMeasure.real (cell (siteRow hBA hAP k) (f w).1 ∩ cell (observe _) (f w).2) = _
      rw [siteRow_cell hBA hAP k]
      change ν.toMeasure.real (cell (head A P k)
        ((inCore hBA k).symm ((inCore hBA k) (regionCoordinates (Plane.block_mono (le_refl k) hAP) hD w).1.1),
          (regionCoordinates (Plane.block_mono (le_refl k) hAP) hD w).1.2) ∩ cell (observe _) (f w).2) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hw]
  have hsmall : L.conjStarAlgEquiv (Wave.rows _ (small p)) =
      Wave.onRegion hD (referenceAt ν (hBA.trans hAP) k) := by
    rw [small_reference ν hBA hAP k (D \ block k P)]
    exact ambient_coordinates hD e _
  have hlarge : L.conjStarAlgEquiv (Wave.rows _ (large p)) = Wave.onRegion hD (referenceAt ν hAP k) := by
    rw [large_reference ν hBA hAP k (D \ block k P)]
    exact ambient_coordinates hD e _
  rw [← hsmall,← hlarge,← hv]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,L.symm_apply_apply,← map_sub,L.norm_map]
  exact Seam.error_sq (siteTable_nonneg ν hBA hAP k (D \ block k P)) (siteLabel hBA k a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam.Sites
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Estimate

/-! The finite prediction price is uniform in the ambient free box.
Fixed old labels and a fixed packet of reports pass to the free limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset UniqueCFT.Entropy Filter
open White (Tag labels)
open Bridge (tags)
open NonGaussian (betaChi boxSum)

variable {S : Finset Site} {D : Finset Tag} {X M E C γ : ℝ} {R : ℕ}
    {ν : Channel.State}

theorem full (a : Bridge.Calibration ν E C γ) (Y : Panel) {Z : ℝ}
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hp : Z / X ≤ M / boxSum ν R)
    (hw : ∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 Z)
    (hv : Bridge.Limited D Z) (he : Disjoint D (tags Y))
    {U V : Finset Label} (h : U ∪ V = labels S D)
    (ht : ∀ x ∈ Y.support, Disjoint S (move x (box R))) :
    cmi (White.H ν X) U V Y.read ≤ Y.support.card * (Z / X) *
      (factor E C γ * (1+M) * (boxSum ν R / ((R:ℝ)+1)^3)) := by
  have hj : Disjoint (U ∪ V) Y.read := by
    rw [h, ← Bridge.tags_read]
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨j,htg,rfl⟩ := mem_image.mp hj
    exact disjoint_left.mp he (by simpa [labels,truth] using hi) htg
  have hu := (disjoint_union_left.mp hj).1
  rw [Bridge.cmi_excess _ _ hu]
  apply le_of_tendsto (Bridge.excess_limit a.free X U V Y.read)
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop (D.image Prod.fst),
    eventually_ge_atTop Y.support,
    eventually_ge_atTop (Y.support.biUnion fun x => move x (box (R+1)))]
    with Λ hS hD hY hR
  rw [← Bridge.cmi_excess _ _ hu]
  exact finite (Λ := Λ) a XY.aligned Y hx hz hm hp
    (fun j hj => hD (mem_image_of_mem _ hj)) ⟨hY,hw⟩ hv he hS h
    (fun _ hi _ hj => hR (mem_biUnion.mpr ⟨_, hi, hj⟩)) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end

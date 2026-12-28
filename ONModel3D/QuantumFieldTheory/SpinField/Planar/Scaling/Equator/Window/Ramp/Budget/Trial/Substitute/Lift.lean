module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Refinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Full

/-! The old magnetic windows can be replaced by all of their true
angles in the restoration estimate. This uses the private-channel
property of the actual mixed experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Entry old localH)

variable {ν : Channel.State} {U Λ S : Finset Site} {D : Finset White.Tag}
    {F G : Finset Entry} {X M E C γ Z : ℝ} {R : ℕ}

/-- Cover the true pins and every old magnetic window by S.
The white readings only need to occur in D. -/
def Generated (S : Finset Site) (D : Finset White.Tag) (A : Finset Entry) : Prop :=
  A.toLeft.toLeft ⊆ S ∧ A.toLeft.toRight ⊆ D ∧ ∀ j ∈ A.toRight, j.2.1 ⊆ S

theorem Generated.cover (h : Generated S D F) :
    F ⊆ old (White.labels S D) ∪ Magnetic.fresh F.toRight := by
  rintro ((i|j)|j) hi
  · exact mem_union_left _ (Magnetic.mem_old.mpr
      (mem_union_left _ ((mem_truth _ _).mpr (h.1 (mem_toLeft.mpr (mem_toLeft.mpr hi))))))
  · exact mem_union_left _ (Magnetic.mem_old.mpr (mem_union_right _
      (mem_image_of_mem _ (h.2.1 (mem_toRight.mpr (mem_toLeft.mpr hi))))))
  exact mem_union_right _ (Magnetic.mem_fresh.mpr (mem_toRight.mpr hi))

theorem Generated.known (h : Generated S D F)
    (hν : ResamplesWindow betaChi U ν) (X : ℝ) (P : Finset Entry) :
    cmi (localH ν X U) P (old (White.labels S D)) (Magnetic.fresh F.toRight) = 0 := by
  apply Magnetic.private_channels hν
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  intro x hx
  exact mem_toLeft.mpr (mem_toLeft.mpr (Magnetic.mem_old.mpr
    (mem_union_left _ ((mem_truth _ _).mpr (h.2.2 j hj hx)))))

private theorem disjoint (S : Finset Site) {Y : Panel} (he : Disjoint D (Bridge.tags Y)) :
    Disjoint (White.labels S D) Y.read := by
  rw [← Bridge.tags_read]
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
  exact disjoint_left.mp he (by simpa [White.labels,truth] using hi) hj'

/-- A restored panel is bounded by its information against true pins,
whole old magnetic windows, and the old white readings. The conditional
information first drops the conditioning by the chain rule. -/
theorem lift (hν : ResamplesWindow betaChi U ν) (X : ℝ) {Y : Panel}
    (h : Generated S D (F ∪ G)) (he : Disjoint D (Bridge.tags Y))
    (hs : S ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (hy : Y.support ⊆ U) :
    cmi (localH ν X U) F G (old Y.read) ≤ cmi (White.H ν X) (White.labels S D) ∅ Y.read := by
  let L := old (White.labels S D)
  let A := Magnetic.fresh (F ∪ G).toRight
  have hw : Disjoint (old Y.read) (L ∪ A) :=
    disjoint_union_right.mpr ⟨Magnetic.old_disjoint (disjoint S he).symm, Magnetic.old_fresh ..⟩
  have ht : Disjoint (old Y.read) G := hw.mono_right (subset_union_right.trans h.cover)
  have hb : Magnetic.Inside U L := by
    apply Magnetic.inside_old.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp hj with ht' | hw'
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht'
      exact hs hi
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw'
    exact hd i hi
  have hc : Magnetic.Inside U (old Y.read) := Magnetic.inside_old.mpr (by rwa [sites_read])
  have hssa := Magnetic.submodular hν X
  rw [cmi_symm]
  have h₁ : cmi (localH ν X U) (old Y.read) G F ≤
      cmi (localH ν X U) (old Y.read) ∅ (G ∪ F) := by
    rw [cmi_chain, empty_union]
    exact le_add_of_nonneg_left (hssa.cmi_nonneg_of_disjoint ht)
  apply h₁.trans
  rw [union_comm G F]
  apply (hssa.cmi_mono (Subset.refl _) h.cover hw).trans
  rw [cmi_chain, empty_union, h.known hν X, add_zero, cmi_symm,
    Magnetic.local_cmi ν X hb (by simp [Magnetic.Inside]) hc]
  have h₀ : Magnetic.H ν X ∅ = White.H ν X ∅ := by
    simpa only [Magnetic.old, image_empty] using Magnetic.H_old ν X ∅
  simp only [L, cmi, empty_union, union_empty, ← Magnetic.old_union, Magnetic.H_old, h₀, le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Lift

/-! The local Fisher price also pays for the panel temporarily removed
near the two walls when the history contains magnetic readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Critical
open Magnetic (Entry old localH)
open Shell.Fisher (factor)

variable {ν : Channel.State} {U Λ S : Finset Site} {D : Finset White.Tag}
    {F G : Finset Entry} {X M E C γ Z : ℝ} {R : ℕ}

/-- Full-lattice restoration, uniform over the old magnetic answers. -/
theorem full (a : Bridge.Calibration ν E C γ) (Y : Panel)
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hp : Z / X ≤ M / boxSum ν R)
    (hw : ∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 Z)
    (hv : Bridge.Limited D Z) (he : Disjoint D (Bridge.tags Y))
    (h : Generated S D (F ∪ G))
    (ht : ∀ x ∈ Y.support, Disjoint S (move x (box R))) :
    cmi (Magnetic.H ν X) F G (old Y.read) ≤ Y.support.card * (Z / X) *
      (factor E C γ * (1+M) * (boxSum ν R / ((R:ℝ)+1)^3)) := by
  let U := ((F ∪ G).biUnion Magnetic.support ∪ (S ∪ D.image Prod.fst)) ∪ Y.support
  have hfg : Magnetic.Inside U (F ∪ G) := fun i hi _ hi' =>
    mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hi'⟩))
  have hy : Y.support ⊆ U := subset_union_right
  have hy' : Magnetic.Inside U (old Y.read) :=
    Magnetic.inside_old.mpr (by rwa [sites_read])
  have hs : S ⊆ U := subset_union_left.trans (subset_union_right.trans subset_union_left)
  have hd : ∀ j ∈ D, j.1 ∈ U := fun _ hj => mem_union_left _
    (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hj)))
  rw [← Magnetic.local_cmi ν X (hfg.mono subset_union_left) (hfg.mono subset_union_right) hy']
  apply (lift (resamplesWindow_of_gibbs (free_isGibbs a.free) U) X h he hs hd hy).trans
  exact Shell.Fisher.full a Y hx hz hm hp hw hv he (union_empty _) ht

/-- The same estimate for a resampled region of an ambient free volume. -/
theorem finite (a : Bridge.Calibration ν E C γ) (σ : SpinConfiguration 2)
    (hν : ResamplesWindow betaChi U (volumeLaw betaChi Λ 0 σ)) (Y : Panel)
    (hu : U ⊆ Λ) (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hp : Z / X ≤ M / boxSum ν R)
    (hd : ∀ j ∈ D, j.1 ∈ U) (hw : Y.Fits U Z) (hv : Bridge.Limited D Z)
    (he : Disjoint D (Bridge.tags Y)) (hs : S ⊆ U)
    (h : Generated S D (F ∪ G))
    (hc : ∀ x ∈ Y.support, move x (box (R+1)) ⊆ Λ)
    (ht : ∀ x ∈ Y.support, Disjoint S (move x (box R))) :
    cmi (localH (volumeLaw betaChi Λ 0 σ) X U) F G (old Y.read) ≤
      Y.support.card * (Z / X) * (factor E C γ * (1+M) *
        (boxSum ν R / ((R:ℝ)+1)^3)) := by
  apply (lift hν X h he hs hd hw.1).trans
  exact Shell.Fisher.finite a σ Y hx hz hm hp (fun j hj => hu (hd j hj))
    ⟨hw.1.trans hu, hw.2⟩ hv he (hs.trans hu) (union_empty _) hc ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end

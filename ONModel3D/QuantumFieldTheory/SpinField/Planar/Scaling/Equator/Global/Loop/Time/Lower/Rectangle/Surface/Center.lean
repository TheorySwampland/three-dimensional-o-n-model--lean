module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Irreducible

/-! The actual coordinate-rectangle net has a scalar global commutant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Set Metric Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Geometry.Pulse (develop plane_develop)
open UniqueCFT.GNS.Spectrum.Completion (horizontal Generated)
open Light (Index Patch)
open Light.Plane (Hilbert localNet origin realize)
open NonGaussian (betaChi)

private theorem horizontal_plane {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H} (h : Generated M)
    (S : Set ℂ) (hs : IsOpen S) : planeNet (horizontal h) S = M S := by
  rw [planeNet_open _ hs]
  change M (UniqueCFT.Geometry.Pulse.plane ⁻¹' develop S) = M S
  rw [plane_develop]

theorem irreducible {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {hν : IsFreeBoundaryState betaChi ν} {hV : (V : Filter Index) ≤ Light.mesh U}
    {ht : Tendsto t U atTop}
    (hgen : Generation hν hV ht) (hl : ExteriorTest hν hV ht)
    (hcy : ∀ D, IsOpen D → D.Nonempty → Cyclic (localNet hν hV ht D) (origin hν hV ht)) :
    ∀ A ∈ (localNet hν hV ht univ).commutant,
      ∃ c : ℂ, A = c • (1 : Hilbert hν hV ht →L[ℂ] Hilbert hν hV ht) := by
  let M := localNet hν hV ht
  let N := horizontal hgen.generated
  have hplane (S : Set ℂ) (hs : IsOpen S) : planeNet N S = M S :=
    horizontal_plane hgen.generated S hs
  have hOuter : Notch.Outer (planeNet N) := by
    intro A B ha hb hn hAB
    rw [hplane _ isClosed_closure.isOpen_compl,hplane _ hb]
    exact outer hgen hl hcy ha hb hn hAB
  have hc : Cyclic (planeNet N univ) (origin hν hV ht) := by
    rw [hplane _ isOpen_univ]
    exact hcy univ isOpen_univ univ_nonempty
  change ∀ A ∈ (M univ).commutant, _
  rw [← hplane _ isOpen_univ]
  apply Splitting.irreducible_of_localized (Light.Plane.origin_norm hν hV ht) hc hOuter hV
  intro ε hε
  let ω : ℕ → Circle × ℂ := fun _ => (1,0)
  have hω : ∀ i, (ω i).2 ∈ cell := by simp [ω,mem_cell]
  obtain ⟨L,_,hFit,hRemove,hbound⟩ := Decay.window_covariance hν ht hω hV hε
  let A := ball (0 : ℂ) 1
  let B := ball (L : ℂ) 1
  let P := Contact.test t ω A
  let Q := Contact.test t ω B
  have hBits : ∀ᶠ p : Index in V, P.bits p ∪ (P.remove Q).bits p ⊆ Patch.total p :=
    hFit.mono fun _ hp => P.fits Q hp
  refine ⟨A,B,P,Q,realize hν hV ht,isOpen_ball,nonempty_ball.mpr one_pos,
    isOpen_ball,nonempty_ball.mpr one_pos,hFit,Light.Plane.realize_origin hν hV ht,?_,?_,hbound⟩
  · rw [hplane _ isOpen_ball]
    exact hl.localized isOpen_ball (window_ball _ _)
      (hBits.mono fun _ hp => Finset.subset_union_left.trans hp) (.of_forall fun _ => Finset.Subset.refl _)
  · rw [hplane _ isOpen_ball]
    refine hl.localized isOpen_ball (window_ball _ _)
      (hBits.mono fun _ hp => Finset.subset_union_right.trans hp) ?_
    filter_upwards [hRemove] with p hp
    rw [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end

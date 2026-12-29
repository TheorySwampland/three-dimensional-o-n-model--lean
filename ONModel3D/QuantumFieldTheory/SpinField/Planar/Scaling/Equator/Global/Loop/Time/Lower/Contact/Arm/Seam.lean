module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Line
public import UniqueCFT.Entropy.Pulse.Propagation
import UniqueCFT.Geometry.Pulse.SliceCausal

/-! Remove finitely many affine seams from the causal shadow on a graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {T : VonNeumannAlgebra H} {Γ : Set Point}

/-- A closed seam lies on one framed spacelike plane. In that frame
its planar preimage lies on a nontrivial affine zero set. -/
structure AffineSeam (N : Net H) (Γ : Set Point) where
  closed : IsClosed Γ
  frame : Point ≃ₜ Point
  motion : Motion H
  covariant : ∀ U : Set Point, IsOpen U → N.alg (frame '' U) = conjugate motion (N.alg U)
  spaced : ∀ z w : ℂ, z ≠ w → spacelike (frame (plane z)) (frame (plane w))
  embedded : Γ ⊆ frame '' range plane
  x : ℝ
  y : ℝ
  c : ℝ
  nontrivial : ¬∀ z : ℂ, x*z.re + y*z.im + c = 0
  equation : ∀ z : ℂ, frame (plane z) ∈ Γ → x*z.re + y*z.im + c = 0

private theorem propagate_point (hp : Propagates N) (f : Slice) (p : Point)
    (h : ∀ q ∈ f.graph, ¬spacelike p q → q ∈ N.localRegion T) : p ∈ N.localRegion T := by
  let U := {x | ∀ q ∈ f.graph, ¬spacelike x q → q ∈ N.localRegion T}
  have hU : IsOpen U := f.open_causal (N.isOpen_localRegion T)
  have hle := hp f U (N.localRegion T) hU (N.isOpen_localRegion T) (fun _ h => h)
  exact ⟨U,hU,h,hle.trans (N.localRegion_le T)⟩

private theorem framed_line (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N)
    (s : AffineSeam N Γ) {A : Set ℂ} (ho : IsOpen A)
    (h : ∀ z ∈ A, s.x*z.re + s.y*z.im + s.c ≠ 0 → s.frame (plane z) ∈ N.localRegion T) :
    s.frame '' develop A ⊆ N.localRegion T := by
  apply (N.localRegion_iff _ (s.frame.isOpenMap _ (isOpen_develop ho))).mpr
  rw [s.covariant _ (isOpen_develop ho),conjugate_le]
  apply affine_line hr hh s.nontrivial ho
  intro z hz hne
  obtain ⟨r,hr',hle⟩ := N.localRegion_develop T s.frame.continuous (h z hz hne)
  rw [s.covariant _ (isOpen_develop Metric.isOpen_ball),conjugate_le] at hle
  refine (N.localRegion_iff _ (isOpen_develop Metric.isOpen_ball)).mpr hle ?_
  change z ∈ plane ⁻¹' develop (Metric.ball z r)
  rw [plane_develop]
  exact Metric.mem_ball_self hr'

/-- The seam frame only propagates points whose causal shadow stays
in the given open subset of the original graph. -/
theorem AffineSeam.cover (s : AffineSeam N Γ) (hr : PlanarRigid Ω (planeNet N))
    (hh : HorizontalRemoval N) (hp : Propagates N) (f : Slice) {U : Set Point}
    (ho : IsOpen U) (h : ∀ q ∈ f.graph ∩ U, q ∉ Γ → q ∈ N.localRegion T) :
    f.graph ∩ U ⊆ N.localRegion T := by
  let A := (s.frame ∘ plane) ⁻¹' {p | ∀ q ∈ f.graph, ¬spacelike p q → q ∈ U}
  have hA : IsOpen A := (f.open_causal ho).preimage (s.frame.continuous.comp continuous_plane)
  have hreg : s.frame '' develop A ⊆ N.localRegion T := by
    apply framed_line hr hh s hA
    intro z hz hn
    apply propagate_point hp f
    intro q hq hc
    refine h q ⟨hq,hz q hq hc⟩ ?_
    rintro hΓ
    obtain ⟨_,⟨w,rfl⟩,rfl⟩ := s.embedded hΓ
    exact hc (s.spaced z w (fun he => hn (s.equation z (he.symm ▸ hΓ))))
  intro q hq
  by_cases hΓ : q ∈ Γ
  · obtain ⟨_,⟨z,rfl⟩,rfl⟩ := s.embedded hΓ
    apply hreg
    refine ⟨plane z,?_,rfl⟩
    change z ∈ plane ⁻¹' develop A
    rw [plane_develop]
    exact f.graph_mem_causal hq.1 hq.2
  exact h q hq hΓ

/-- The induction removes a closed seam from an open set at each step.
No separation between distinct seams is required. -/
theorem finite_seams {ι : Type*} (hr : PlanarRigid Ω (planeNet N))
    (hh : HorizontalRemoval N) (hp : Propagates N) (f : Slice) {U : Set Point}
    (ho : IsOpen U) (J : Finset ι) (Z : ι → Set Point)
    (hZ : ∀ i ∈ J, Nonempty (AffineSeam N (Z i)))
    (h : ∀ q ∈ f.graph ∩ U, q ∉ ⋃ i ∈ J, Z i → q ∈ N.localRegion T) :
    f.graph ∩ U ⊆ N.localRegion T := by
  classical
  induction J using Finset.induction_on generalizing U with
  | empty => exact fun q hq => h q hq (by simp)
  | @insert i J _ ih =>
    obtain ⟨s⟩ := hZ i (Finset.mem_insert_self _ _)
    have hrest : f.graph ∩ (U \ Z i) ⊆ N.localRegion T := by
      refine ih (ho.sdiff s.closed) (fun j hj => hZ j (Finset.mem_insert_of_mem hj)) ?_
      intro q hq hn
      apply h q ⟨hq.1,hq.2.1⟩
      rw [Finset.set_biUnion_insert,mem_union,not_or]
      exact ⟨hq.2.2,hn⟩
    exact s.cover hr hh hp f ho (fun _ hq hn => hrest ⟨hq.1,hq.2,hn⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end

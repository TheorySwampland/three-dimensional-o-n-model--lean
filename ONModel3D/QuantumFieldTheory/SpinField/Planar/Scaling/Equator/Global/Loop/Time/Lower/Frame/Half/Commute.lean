module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record.Event
public import UniqueCFT.Entropy.Notch.Level
public import UniqueCFT.Entropy.Planar.Net
public import UniqueCFT.Conformal.Spectrum.Horizontal

/-! Magnetic compressions commute for windows separated point by point by lines. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set
open Critical
open QFTInfra.WightmanAxiom
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Entropy (Notch.Compatible)
open UniqueCFT.GNS.Spectrum (SpatialRotation.matrix SpatialRotation.proper)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Geometry.Pulse (plane)
open Equator.Rigid.Special.Axis.MagneticNet
open Projection.Gevrey (windows)
open scoped InnerProductSpace

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {S : Projection.Entire.System A (windows (5/4))} {hl : A.IsLocal}
    {hw : A.Represents W} {hW : IsWightmanMultiplet W}
    {J : E →ₗᵢ[ℂ] H} {G : Ground H}
    (h : LocalEmbedding (ground S hl hw hW) G J)
    (K : Kinematics (ground S hl hw hW))

/-- The operator extends the magnetic compression of X from the magnetic image. -/
private def Extends (J : E →ₗᵢ[ℂ] H) (X L : H →L[ℂ] H) : Prop :=
  (∀ x, L (J x) = J (compress J X x)) ∧ ∀ x, star L (J x) = J (star (compress J X) x)

private theorem commute_of_extends {X L B : H →L[ℂ] H} (hL : Extends J X L)
    (hc : Commute L B) : Commute (compress J X) (compress J B) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x,compress J X (compress J B y)⟫_ℂ = ⟪x,compress J B (compress J X y)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ← inner_conj_symm,compress_inner,inner_conj_symm,← hL.2,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ← inner_conj_symm x,compress_inner,inner_conj_symm,← hL.1]
  exact congrArg (fun T : H →L[ℂ] H => ⟪J x,T (J y)⟫_ℂ) hc.eq

include h K in
private theorem extends_wedge (a : Circle) (b : ℂ) {X : H →L[ℂ] H}
    (hX : X ∈ G.net.alg (wedge (plane b) (SpatialRotation.matrix a) (SpatialRotation.proper a))) :
    ∃ L ∈ G.net.alg (wedge (plane b) (SpatialRotation.matrix a) (SpatialRotation.proper a)),
      Extends J X L := by
  obtain ⟨L,hL,_,h₁,h₂⟩ := h.strong (wedge_open _ _ _) (wedge_standard _ _ _ G).2
    (compress_frame _ _ _ h K hX)
  exact ⟨L,hL,h₁,h₂⟩

variable {M : Set ℂ → VonNeumannAlgebra H} (hM : Generated M) (hc : Notch.Compatible M G.net)
    (hcyc : ∀ C : Set ℂ, IsOpen C → C.Nonempty → Cyclic (M C) G.vacuum)

include hc in
private theorem far_commutant (a : Circle) (b : ℂ) :
    M (far a b) ≤ (G.net.alg (wedge (plane b) (SpatialRotation.matrix a)
      (SpatialRotation.proper a))).commutant :=
  (hc (far_open a b) ((Equator.Rigid.Special.Axis.Transfer.frame _ _ _).isOpenMap _
    (UniqueCFT.Geometry.Wedge.isOpen_opposite 0)) (plane_far a b)).trans (frame_apart _ _ _ G)

include h hM hc hcyc in
private theorem agree_once {a a' : Circle} {b b' : ℂ} (hne : (a':ℂ) ≠ -a) {X L L' : H →L[ℂ] H}
    (hL : L ∈ G.net.alg (wedge (plane b) (SpatialRotation.matrix a) (SpatialRotation.proper a)))
    (hL' : L' ∈ G.net.alg (wedge (plane b') (SpatialRotation.matrix a') (SpatialRotation.proper a')))
    (hx : Extends J X L) (hx' : Extends J X L') : L = L' := by
  have ho := (far_open a b).inter (far_open a' b')
  have hs {a : Circle} {b : ℂ} {L : H →L[ℂ] H}
      (hL : L ∈ G.net.alg (wedge (plane b) (SpatialRotation.matrix a) (SpatialRotation.proper a)))
      {C : Set ℂ} (hC : C ⊆ far a b) : L ∈ (M C).commutant := by
    have hd := UniqueCFT.Entropy.PulseWord.Algebra.anti ((hM.mono hC).trans (far_commutant hc a b))
    rw [VonNeumannAlgebra.commutant_commutant] at hd
    exact hd hL
  refine eq_of_vacuum (hcyc _ ho (far_overlap a a' b b' hne)) (hs hL inter_subset_left)
    (hs hL' inter_subset_right) ?_
  rw [← h.vacuum,hx.1,hx'.1]

include h K hM hc hcyc in
/-- Every separating line sees the same extension of the magnetic compression. -/
theorem compress_commute {X Y : Set ℂ} (hX : IsOpen X) (hb : Bornology.IsBounded X)
    (hY : IsOpen Y) (hsep : ∀ y ∈ Y, ∃ a b, X ⊆ side a b ∧ y ∈ far a b)
    {A₀ B₀ : H →L[ℂ] H} (hA : A₀ ∈ M X) (hB : B₀ ∈ M Y) :
    Commute (compress J A₀) (compress J B₀) := by
  have hwedge {a : Circle} {b : ℂ} (hs : X ⊆ side a b) :
      A₀ ∈ G.net.alg (wedge (plane b) (SpatialRotation.matrix a) (SpatialRotation.proper a)) :=
    hc hX (wedge_open _ _ _) ((image_mono hs).trans (plane_side a b)) hA
  obtain ⟨b₀,h₀⟩ := exists_side hb 1
  obtain ⟨L,hL,hx⟩ := extends_wedge h K 1 b₀ (hwedge h₀)
  let i : Circle := ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
  obtain ⟨b₁,h₁⟩ := exists_side hb i
  obtain ⟨L₁,hL₁,hx₁⟩ := extends_wedge h K i b₁ (hwedge h₁)
  have he₁ : L₁ = L := agree_once h hM hc hcyc
    (by
      intro he
      have := congrArg Complex.re he
      norm_num [i] at this) hL₁ hL hx₁ hx
  have hall {a : Circle} {b : ℂ} (hs : X ⊆ side a b) :
      L ∈ G.net.alg (wedge (plane b) (SpatialRotation.matrix a) (SpatialRotation.proper a)) := by
    obtain ⟨L₂,hL₂,hx₂⟩ := extends_wedge h K a b (hwedge hs)
    have he : L₂ = L := by
      by_cases hn : (a:ℂ) = -1
      · rw [← he₁]
        refine agree_once h hM hc hcyc ?_ hL₂ hL₁ hx₂ hx₁
        intro he
        have := congrArg Complex.im he
        norm_num [i,hn] at this
      · refine (agree_once h hM hc hcyc ?_ hL hL₂ hx hx₂).symm
        simpa using hn
    exact he ▸ hL₂
  apply commute_of_extends hx
  let Q := UniqueCFT.Entropy.Planar.algebra (fun _ => ({L} : Set (H →L[ℂ] H))) univ
  have hQ : M Y ≤ Q.commutant := by
    refine hM.generate Y _ hY fun y hy => ?_
    obtain ⟨a,b,hs,hf⟩ := hsep y hy
    refine ⟨far a b,far_open a b,hf,(far_commutant hc a b).trans
      (UniqueCFT.Entropy.PulseWord.Algebra.anti ?_)⟩
    rw [UniqueCFT.Entropy.Planar.algebra_le]
    rintro _ rfl
    exact hall hs
  exact VonNeumannAlgebra.mem_commutant_iff.mp (hQ hB) L
    (UniqueCFT.Entropy.Planar.mem_algebra (mem_singleton L))

/-- The magnetic projection exchanges the two windows between its corners. -/
theorem corner_exchange {A₀ B₀ : H →L[ℂ] H} (hc : Commute (compress J A₀) (compress J B₀)) :
    let p := J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint
    p * A₀ * p * B₀ * p = p * B₀ * p * A₀ * p := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg J (DFunLike.congr_fun hc.eq (J.toContinuousLinearMap.adjoint x))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

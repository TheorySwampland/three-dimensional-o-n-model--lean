module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Modular
public import UniqueCFT.Conformal.Modular.Sector.Four
public import UniqueCFT.Conformal.Sector.Propagation

/-! The disk and ray identities are invariant under a unitary equivalence
of the vacuum representations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Filter MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular.Sector (DiskLaw scaled_standard)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Geometry.Wedge (Motion Point)
open UniqueCFT.Entropy.Planar (represent)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : Ground H} {G' : Ground K} {U : H ≃ₗᵢ[ℂ] K}

omit [CompleteSpace H] [CompleteSpace K] in
private theorem four {A B C D : Motion H} {A' B' C' D' : Motion K}
    (ha : ∀ x, U (A x) = A' (U x)) (hb : ∀ x, U (B x) = B' (U x))
    (hc : ∀ x, U (C x) = C' (U x)) (hd : ∀ x, U (D x) = D' (U x))
    (e : A * B⁻¹ = C * D⁻¹) : A' * B'⁻¹ = C' * D'⁻¹ := by
  have hi {L : Motion H} {R : Motion K} (hl : ∀ x, U (L x) = R (U x)) (x) :
      R.symm (U x) = U (L.symm x) := by
    rw [LinearIsometryEquiv.symm_apply_eq, ← hl, L.apply_symm_apply]
  refine LinearIsometryEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := U.surjective y
  change A' (B'.symm (U x)) = C' (D'.symm (U x))
  rw [hi hb, hi hd, ← ha, ← hc]
  exact congrArg U (DFunLike.congr_fun e x)

theorem transport_disk (hu : U G.vacuum = G'.vacuum)
    (he : ∀ O : Set Point, represent U (G.net.alg O) = G'.net.alg O)
    (h : DiskLaw G) : DiskLaw G' := by
  intro A B C D hq ha hb hc hd
  filter_upwards [h hq ha hb hc hd] with R hR
  intro hr r hr'
  have ht : 0 < 2*R := mul_pos zero_lt_two hr
  exact four (represent_boost (scaled_standard G ht hq.fit11) (scaled_standard G' ht hq.fit11) hu (he _) r)
    (represent_boost (scaled_standard G ht hq.fit01) (scaled_standard G' ht hq.fit01) hu (he _) r)
    (represent_boost (scaled_standard G ht hq.fit10) (scaled_standard G' ht hq.fit10) hu (he _) r)
    (represent_boost (scaled_standard G ht hq.fit00) (scaled_standard G' ht hq.fit00) hu (he _) r)
    (hR hr hr')

theorem transport_rays (he : ∀ O : Set Point, represent U (G.net.alg O) = G'.net.alg O)
    (h : Rays G) : Rays G' := by
  intro c b hc hb
  rw [← he, ← he, h c b hc hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

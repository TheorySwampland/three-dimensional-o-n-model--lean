module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Piece
public import UniqueCFT.Analysis.Modular.Bisognano.Vector
import Mathlib.Tactic.Linarith

/-!
# A scalar half-turn test for the three real partners

Comparing a candidate partner to the canonical top boundary against
one-leg windows determines its orthogonal projection onto the first
sector. A one-sided norm estimate removes the remaining component.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra Complex Inversion ClosedSubmodule
open UniqueCFT.Diamond (minkowski)
open scoped Real InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {D : Set (Point 2)}

def Boundary (S : Sector J D H) (f : RealTest) (z : E) : Prop :=
  ‖z‖ ≤ ‖leg J 0 f‖ ∧ ∃ F : ℂ → H, Bisognano.Crossing S.space F ∧ F 0 = S.vector f ∧
    ∀ g, Inside D g → ⟪leg J 0 g, z⟫_ℂ = ⟪S.vector g, F (π * I)⟫_ℂ

theorem Boundary.reflection {S : Sector J D H} {f : RealTest} {z : E}
    (h : S.Boundary f z) (hf : Inside D f) :
    S.embed (polar S.space (S.vector f)) = z := by
  obtain ⟨hn, F, hc, h₀, hp⟩ := h
  rw [← h₀, ← hc.reflection]
  let u := F (π * I)
  have hnorm : ‖z‖ ≤ ‖S.embed u‖ := by
    rwa [S.embed.norm_map, show u = polar S.space (S.vector f) by rw [← h₀]; exact hc.reflection,
      (polar S.space).norm_map, ← S.embed.norm_map (S.vector f), S.apply f hf]
  have he : (innerSL ℂ z).comp S.embed.toContinuousLinearMap = innerSL ℂ u := by
    apply ContinuousLinearMap.ext_on S.cyclic
    rintro _ ⟨g, hg, rfl⟩
    change ⟪z, S.embed (S.vector g)⟫_ℂ = ⟪u, S.vector g⟫_ℂ
    rw [S.apply g hg, ← inner_conj_symm, hp g hg, inner_conj_symm]
  have hh : ⟪z, S.embed u⟫_ℝ = ‖S.embed u‖ ^ 2 := by
    have h₁ : ⟪z, S.embed u⟫_ℂ = ⟪u, u⟫_ℂ := DFunLike.congr_fun he u
    rw [inner_real_eq_re_inner, h₁, ← inner_real_eq_re_inner, real_inner_self_eq_norm_sq,
      S.embed.norm_map]
  have hzero : ‖z - S.embed u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hh]
    linarith only [pow_le_pow_left₀ (norm_nonneg z) hnorm 2]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hzero (sq_nonneg _))))).symm

variable {K : Point 2 × Point 2 → ℝ} (S : Sector J region H) {Δ : ℝ} {θ : Conjugation E}

theorem inverts_of_boundary (hk : Band.Controls J region K)
    (hs : ∀ f (hf : Inside region f) (h : ∀ x ∈ tsupport ⇑f, minkowski x x < 0),
      S.Boundary f (leg J 0 (window false Δ hf (fun x hx => (h x hx).ne))))
    (hp : ∀ f (hf : Inside region f) (h : ∀ x ∈ tsupport ⇑f, 0 < minkowski x x ∧ 0 < x 0),
      S.Boundary f (phaseFactor Δ • leg J 0
        (window false Δ hf (fun x hx => (h x hx).1.ne'))))
    (hm : ∀ f (hf : Inside region f) (h : ∀ x ∈ tsupport ⇑f, 0 < minkowski x x ∧ x 0 < 0),
      S.Boundary f (θ.act (phaseFactor Δ • leg J 0
        (window true Δ hf (fun x hx => (h x hx).1.ne'))))) :
    S.Inverts future Δ θ := by
  apply S.inverts_of_pieces hk
  · intro f hf h
    exact ⟨_, window_inside false Δ hf _ (fun x hx => spacelike (hf.2 hx) (h x hx)),
      (hs f hf h).reflection hf⟩
  · intro f hf h
    exact ⟨_, window_inside false Δ hf _ (fun x hx => positive (hf.2 hx) (h x hx).1 (h x hx).2),
      (hp f hf h).reflection hf⟩
  · intro f hf h
    exact ⟨_, window_inside true Δ hf _ (fun x hx => negative (hf.2 hx) (h x hx).1 (h x hx).2),
      (hm f hf h).reflection hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector
end

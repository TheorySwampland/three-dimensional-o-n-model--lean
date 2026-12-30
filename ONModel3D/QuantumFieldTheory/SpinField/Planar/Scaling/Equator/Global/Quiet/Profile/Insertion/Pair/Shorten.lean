module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Bound

/-! A simultaneous comparison of arbitrary corrected holes at the
two lattice sites. The same factor from the separating annulus
multiplies the original covariance and both endpoint errors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)

variable {F : Frame} {T : Rate F.ν} {B C a r x l b d σ K H u v D : ℝ}
    {P : Pricing F.ν B} {z : Site} {f : Point 2 → ℝ}

theorem Pairing.shorten (p : F.Pairing f z d d D) (h : F.Chain T C a r x l b)
    (hl : F.Ready P l) (hd : T.margin*b = d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ w ∈ ({0,z} : Finset Site), ∀ y, dist y (F.position w) ≤ 34*b →
      |f y - f (F.position w)| ≤ H * dist y (F.position w)^σ)
    (ω : Point 2 → ℝ) (hu : u ∈ Icc l b) (hv : v ∈ Icc l b) :
    let M := F.endpointCost P T C K H σ a r x b d ω
    let E := F.changeCost P T C K H σ a r x d
    |F.pair u v z f ω| ≤ D * M 0 * M z ∧
    ∀ u' ∈ Icc u b, ∀ v' ∈ Icc v b,
      |F.pair u v z f ω - F.pair u' v' z f ω| ≤
        D * E u' * M z + D * M 0 * E v' := by
  have h₁ := h.endpoint hl hd hs hσ hr hx he hρ hk hK hf hH (hh 0 (by simp)) ω hu
  have h₂ := h.endpoint hl hd hs hσ hr hx he hρ hk hK hf hH (hh z (by simp)) ω hv
  refine ⟨p.cov h₁.1 h₂.1,fun u' hu' v' hv' => ?_⟩
  have h₃ := (h.endpoint hl hd hs hσ hr hx he hρ hk hK hf hH (hh 0 (by simp)) ω
    (u := u') ⟨hu.1.trans hu'.1,hu'.2⟩).1
  have h₄ := (h.endpoint hl hd hs hσ hr hx he hρ hk hK hf hH (hh z (by simp)) ω
    (u := v') ⟨hv.1.trans hv'.1,hv'.2⟩).1
  rw [pair_sub (covered_weight p.smooth p.compact) h₁.1.bounded h₂.1.bounded
    h₃.bounded h₄.bounded]
  exact (abs_add_le _ _).trans
    (add_le_add (p.cov (h₁.2 u' hu') h₂.1) (p.cov h₃ (h₂.2 v' hv')))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

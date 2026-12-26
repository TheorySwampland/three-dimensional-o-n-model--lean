module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Change
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Mass

/-! Uniform likelihood estimates for any pair of samples differing on
one real column. Second-plane columns leave the weight unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

open Mesh
variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (n : Flow (Side E))
  (q : Base N V E) (i : Index E) {W W' : Sample m (Index E)}

theorem column (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ 1)
    (hcentral : ‖q.2 (i.1.1.1,true)‖ ≤ C) (hcount : (Arrow.total n i.1.1 : ℝ) ≤ K)
    (hx : safe (radii (G.path Δ (q,W)) i.1.1)) (hy : safe (radii (G.path Δ (q,W')) i.1.1))
    (h : Agree i W W') (hd : 0 ≤ d) (hne : Near d i W W') :
    mass G Δ t n (q,W) ≤ Real.exp (L C K * d) * mass G Δ t n (q,W') := by
  have hr (l : Side E) (hl : l ≠ i.1.1) :
      radii (G.path Δ (q,W)) l = radii (G.path Δ (q,W')) l :=
    h.radii_eq G q Δ (fun he => hl (congrArg Prod.fst he))
  have hb := close_paths (x := G.path Δ (q,W)) (y := G.path Δ (q,W')) G hΔ hm rfl hr hx hy hd (h.radii_near hd hne G q Δ i.1.1)
  exact hb.bound G.u G.v t n ((norm_nonneg _).trans hcentral)
    (k_bound G hcentral hy) hcount

theorem second (Δ : ℝ) (hi : i.1.2 = false) (h : Agree i W W') :
    mass G Δ t n (q,W) = mass G Δ t n (q,W') := by
  have hr (l : Side E) : radii (G.path Δ (q,W)) l = radii (G.path Δ (q,W')) l := by
    apply h.radii_eq
    exact fun he => Bool.noConfusion ((congrArg Prod.snd he).trans hi)
  have hk : G.k (G.path Δ (q,W)) true = G.k (G.path Δ (q,W')) true := by
    funext l
    rw [terminal_eq, terminal_eq, hr]
    rfl
  have hc : innerRate Δ (G.path Δ (q,W)) true = innerRate Δ (G.path Δ (q,W')) true := by
    funext a
    rw [rate_eq, rate_eq, hr]
  simp only [mass, hk, hc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end

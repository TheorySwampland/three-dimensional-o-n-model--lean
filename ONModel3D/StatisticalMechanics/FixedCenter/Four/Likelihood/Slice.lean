module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Cutoff

/-! The likelihood as a function of one column, with all other
increments and both planes of the starting data fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq E] (G : Graph N V E) (t : E → ℝ)
  (n : Flow (Side E)) (q : Base N V E) (W : Mesh.Sample m (Index E)) (i : Index E)

def slice (Δ : ℝ) (w : Clip.Column m) := mass G Δ t n (q,Clip.splice W i w)

theorem measurable_slice (Δ : ℝ) : Measurable (slice G t n q W i Δ) :=
  (measurable_mass G Δ t n).comp (measurable_const.prodMk
    ((Clip.continuous_splice i).comp (continuous_const.prodMk continuous_id)).measurable)

theorem slice_nonneg (hΔ : 0 < Δ) (w : Clip.Column m) :
    0 ≤ slice G t n q W i Δ w := mass_nonneg G hΔ t n _

theorem slice_second (Δ : ℝ) (hi : i.1.2 = false) (w w' : Clip.Column m) :
    slice G t n q W i Δ w = slice G t n q W i Δ w' :=
  second G t n q i Δ hi (splice_agree W i w w')

omit [Fintype V] [Fintype E] in
theorem safe_splice (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b)
    (hsmall : b*C + 2*R ≤ 1/2) (hcentral : ‖q.2 (i.1.1.1,true)‖ ≤ C)
    (hrest : ∀ l : Fin 2, ((i.1.1,true),l) ≠ i → Mesh.maximum W ((i.1.1,true),l) ≤ R)
    (w : Clip.Column m) (hw : Mesh.maximum w () < R) :
    safe (radii (G.path Δ (q,Clip.splice W i w)) i.1.1) := by
  refine safe_of_maximum G q _ i.1.1 hΔ hm hsmall hcentral fun l => ?_
  by_cases he : ((i.1.1,true),l) = i
  · rw [he, Clip.maximum_splice]
    exact hw.le
  rw [Clip.maximum_splice_other W he]
  exact hrest l he

theorem splice_bound (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hb : b ≤ 1)
    (hsmall : b*C + 2*R ≤ 1/2) (hcentral : ‖q.2 (i.1.1.1,true)‖ ≤ C)
    (hcount : (Arrow.total n i.1.1 : ℝ) ≤ K)
    (hrest : ∀ l : Fin 2, ((i.1.1,true),l) ≠ i → Mesh.maximum W ((i.1.1,true),l) ≤ R)
    (w : Clip.Column m) (hw : Mesh.maximum w () < R) (w' : Clip.Column m)
    (hw' : Mesh.maximum w' () < R) (hd : 0 ≤ d)
    (hdist : ∀ j : Fin m, |Mesh.X w (j.val+1) () - Mesh.X w' (j.val+1) ()| ≤ d) :
    slice G t n q W i Δ w ≤ Real.exp (L C K * d) * slice G t n q W i Δ w' :=
  column G t n q i hΔ (hm.trans hb) hcentral hcount
    (safe_splice G q W i hΔ hm hsmall hcentral hrest w hw)
    (safe_splice G q W i hΔ hm hsmall hcentral hrest w' hw') (splice_agree W i w w')
    hd (splice_near W i w w' hdist)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end

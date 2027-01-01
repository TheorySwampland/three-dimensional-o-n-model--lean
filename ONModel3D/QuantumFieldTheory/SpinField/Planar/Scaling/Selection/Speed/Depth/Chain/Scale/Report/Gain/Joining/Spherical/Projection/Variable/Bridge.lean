module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Variable.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Resolve
import Mathlib.Tactic.Positivity

/-! Absolute positions vary with the width. The linear estimate is
uniform, and the transverse column calculation uses the same
parent neighborhood as the spatial weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

open Projection.Orientation

namespace Variable

variable {n b m : ℕ} {μ c : ℝ}


open Tower

variable {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K C D κ γ a τ : ℝ}
    {x : Sheet W k (n*b)} {y : Sheet W k n}
    {T : Point 2 → W →L[ℝ] W}
    {f : Tower.Kernel W E b γ c C}


variable {z : Z → Space} {p : Choice b c κ}
    (g : Guide f k K μ D τ a z p)
    (r : ∀ n, Sheet W k n) (A : ∀ n, (r (n*b)).V →L[ℝ] (r n).V)

def edgeAt (e : m = n*b) (hc : c/n ≤ a)
    (h : Rule (r (n*b)) (r n) (A n) μ γ c C K f.q f.s f.T) :
    Edge (g.site r m) (g.site r n) f.q f.s (Guide.step r A e) ↥p.S := by
  subst m
  exact h.edge g hc

theorem transfer (e : m = n*b)
    (h : Rule (r (n*b)) (r n) (A n) μ γ c C K f.q f.s f.T)
    (hm : ∀ t ∈ (r (n*b)).c.live, (∀ i : Cell (n*b), t ≠ {i}) → ∀ v : (r (n*b)).G t,
      Canvas.Column (A n) (around n b 2) (D*(b:ℝ)^(-γ)) t v)
    (x : (r m).V) (hx : (g.site r m).Q f.q x = 0) :
    ∃ l : Move (r m).family (r n).family (Guide.nearby e) (D*(b:ℝ)^(-γ)),
      l.Transfers x (Guide.step r A e x) := by
  subst m
  have hd : 0 ≤ D := (mul_nonneg (sq_nonneg _) (zero_le_one.trans f.one)).trans g.high
  refine Canvas.move (A n) x (by positivity) fun t ht => ?_
  by_cases he : ∃ i, t = {i}
  · obtain ⟨i,rfl⟩ := he
    obtain ⟨⟨y,j⟩,rfl⟩ := (Cell.split n b).surjective i
    exact h.column g.baseCost g.high y j _ (congrFun hx _)
  exact hm t ht (not_exists.mp he) _

variable {σ : ℝ} {t : Path b m c a τ}

structure Stages (r : ∀ n, Sheet W k n) (A : ∀ n, (r (n*b)).V →L[ℝ] (r n).V)
    (t : Path b m c a τ) (μ D γ C K : ℝ) (q : W →L[ℝ] E) (s : E →L[ℝ] W)
    (T : Point 2 → W →L[ℝ] W) where
  one : ∀ i : Fin m,
    let n := t.n i.succ
    Rule (r (n*b)) (r n) (A n) μ γ c C K q s T
  many : ∀ i : Fin m,
    let n := t.n i.succ
    ∀ s ∈ (r (n*b)).c.live, (∀ x : Cell (n*b), s ≠ {x}) → ∀ v : (r (n*b)).G s,
      Canvas.Column (A n) (around n b 2) (D*(b:ℝ)^(-γ)) s v

def ladder (t : Path b m c a τ) (j : E →L[ℝ] W)
    (h : Stages r A t μ D γ C K f.q f.s f.T) (hq : ‖f.q‖ ≤ K) (hs : ‖f.s‖ ≤ K)
    (hj : ‖j‖ ≤ K) (he : ‖1-f.q.comp j‖ ≤ 1/2)
    (g : Guide f k K μ D τ a z p) :
    Ladder (fun i => (r (t.n i)).V) (fun i => Cell (t.n i)) E W Z ↥p.S K where
  site i := g.site r (t.n i)
  q := f.q
  b := f.s
  j := j
  A i := Guide.step r A (t.next i)
  one := f.one.trans ((le_max_left ..).trans g.weight)
  read := hq
  write := hs
  micro := hj
  project := (f.w 0).read
  error := he
  edge i := edgeAt g r A (t.next i) (t.close i.succ) (h.one i)

end Variable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

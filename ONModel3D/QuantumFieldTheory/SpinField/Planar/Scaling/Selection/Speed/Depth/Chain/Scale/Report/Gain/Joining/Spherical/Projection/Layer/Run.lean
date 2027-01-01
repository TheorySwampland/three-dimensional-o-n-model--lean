module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Build the projected ladder from a microscopic injection and the
single registration law on each consecutive pair of sheets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

structure Run (f : Kernel W E b γ c C) (k K μ D : ℝ)
    (z : Z → Space) (p : Choice b c κ) (t : Path b m c a τ) where
  guide : Guide f k K μ D τ a z p
  r : ∀ n, Sheet W k n
  A : ∀ n, (r (n*b)).V →L[ℝ] (r n).V
  law : ∀ i : Fin m, Law f (r (t.n i.succ*b)) (r (t.n i.succ)) (A (t.n i.succ)) μ D
  j : E →L[ℝ] W
  read : ‖f.q‖ ≤ K
  write : ‖f.s‖ ≤ K
  micro : ‖j‖ ≤ K
  error : ‖1-f.q.comp j‖ ≤ 1/2

namespace Run

variable {f : Kernel W E b γ c C} {z : Z → Space} {p : Choice b c κ}
    {t : Path b m c a τ} (r : Run f k K μ D z p t)

abbrev V (i : Fin (m+1)) := (r.r (t.n i)).V

def ladder : Ladder r.V (fun i => Cell (t.n i)) E W Z ↥p.S K where
  site i := r.guide.site r.r (t.n i)
  q := f.q
  b := f.s
  j := r.j
  A i := Guide.step r.r r.A (t.next i)
  one := f.one.trans ((le_max_left ..).trans r.guide.weight)
  read := r.read
  write := r.write
  micro := r.micro
  project := (f.w 0).read
  error := r.error
  edge i := r.guide.edgeAt r.r r.A (t.next i) (r.law i) (t.close i.succ)

def payment (M : ℕ) (h : ∀ n > 0, ∀ x : Space, (patch (n*b) x (2/n)).card ≤ M*b^3) :
    r.ladder.Payment b γ D M where
  f i := (r.r (t.n i)).family
  weights i j := (r.r (t.n j)).weights r.guide.baseCost r.guide.unit τ a z i
  N i := Guide.nearby (t.next i)
  number i := Path.number (t.next i) fun x => by exact_mod_cast h _ (t.positive _) x
  near l i := Path.near (t.next i) r.guide.radius r.guide.rate (t.far _) (z l)
  transfer i := r.guide.transfer r.r r.A (t.next i) (r.law i)

theorem decay (M : ℕ) (h : ∀ n > 0, ∀ x : Space, (patch (n*b) x (2/n)).card ≤ M*b^3)
    (hσ : 0 < σ) (hγ : 6*σ ≤ γ-3) (hc : 2*D*M ≤ 4*K^2)
    (he : 4*gain (4*K^2)^2 * ((b:ℝ)^(-σ))^2 ≤ 1/2) :
    r.ladder.Decay (((b:ℝ)^(-σ))^2) :=
  r.ladder.decay (r.payment M h) (by exact_mod_cast r.guide.base) hσ hγ
    ((mul_nonneg (sq_nonneg _) (zero_le_one.trans f.one)).trans r.guide.high)
    (Nat.cast_nonneg _) hc he

end Run

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

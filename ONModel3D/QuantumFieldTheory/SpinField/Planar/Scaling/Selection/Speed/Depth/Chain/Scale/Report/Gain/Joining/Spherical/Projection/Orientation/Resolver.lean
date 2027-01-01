module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Bridge
import Mathlib.Tactic.Positivity

/-! Use opposite local orientations with the same operators on the
singleton coordinates. This allows reflection of the entire ladder
without requiring any spatial rotation of the low test basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Orientation

open Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

open QFTInfra.Foundation (Point)

variable {q : W →L[ℝ] E} {s j : E →L[ℝ] W} {T : Point 2 → W →L[ℝ] W}
    {e : ℝ}


variable (r : ∀ n, Sheet W k n) (A : ∀ n, (r (n*b)).V →L[ℝ] (r n).V)
    (t : Path b m c a τ) (z : Z → Space)

theorem resolve [CompleteSpace E] (p : Choice b c κ)
    (h : Ready b γ c C K e q s j T) (hb : Tower.Budget b γ c κ C k K μ D σ τ a)
    (hd : Stages r A t μ D γ T) :
    ∃ G : Projected r t K E Z, Verifies r A t z G σ e q s j ∧
      ∀ i l, G.P l i = (r (t.n i)).c.change (r (t.n i)).G (G.r l i) := by
  obtain ⟨⟨f,rfl,rfl,rfl⟩,hr,hw,hj,hc,he⟩ := h
  let g := hb.guide f z p
  let l := ladder r A t j hd hr hw hj hc g
  obtain ⟨⟨N,hN,hd'⟩,hy⟩ := hb.room
  let fee : l.Payment b γ D N := {
    f := fun i => (r (t.n i)).family
    weights := fun i j => (r (t.n j)).weights g.baseCost g.unit τ a z i
    N := fun i => Guide.nearby (t.next i)
    number := fun i => Path.number (t.next i) fun x => by exact_mod_cast hN _ (t.positive _) x
    near := fun i j => Path.near (t.next j) g.radius g.rate (t.far _) (z i)
    transfer := fun i => transfer g r A (t.next i) (hd.one i) (hd.many i) }
  have h₀ := l.decay fee (by exact_mod_cast g.base) hb.positive hb.gap
    ((mul_nonneg (sq_nonneg _) (zero_le_one.trans f.one)).trans g.high)
    (Nat.cast_nonneg _) hd' hy
  let : Nonempty ↥p.S := p.nonempty.to_subtype
  refine ⟨l.system,?_,fun _ _ => rfl⟩
  refine ⟨l.control h₀,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ => rfl,?_,?_,?_⟩
  · exact ((l.site 0).error f.q j (hb.unitCost.trans hb.unitBound) hj).trans he
  · exact fun _ _ => rfl
  exact fun i j => (r _).weights hb.unitCost hb.unitBound τ a z i

end Orientation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Leaf
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Origin
import Mathlib.Tactic

/-! Away from selected edges every factor is unchanged. On a selected
edge the central increase more than pays for the possible contraction
of a planar modulus at its endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Four.Stream (Graph Profile Positive Center Branch)

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {X : Finset V} {Y : Finset E} {s L : ℝ} {p : Profile N V E}

variable {e : E}

omit [DecidableEq V] [DecidableEq E] in
theorem outside (hc : Covers G X Y) (he : e ∉ Y) :
    G.u e ∉ X ∧ G.v e ∉ X := not_or.mp fun h => he (hc e h)

omit [DecidableEq V] [DecidableEq E] in
theorem corner_outside (hc : Covers G X Y) (he : e ∉ Y) (o : Bool) :
    Leaf.corner G.u G.v (e,o) ∉ X := by
  cases o
  exacts [(outside hc he).2, (outside hc he).1]

theorem α_eq (s L : ℝ) (hc : Covers G X Y) (p : Profile N V E)
    (he : e ∉ Y) (l o : Bool) :
    G.α (change G s L X Y p) l (e,o) = G.α p l (e,o) := by
  simp only [Stream.Graph.α, A_eq G s L Y p (corner_outside hc he o), center,
    ite_eq_right he, add_zero]

theorem rate_eq (s L : ℝ) (hc : Covers G X Y) (p : Profile N V E)
    (he : e ∉ Y) (l o r : Bool) :
    G.branchRate s (change G s L X Y p) l ((e,o),r) = G.branchRate s p l ((e,o),r) := by
  simp only [Stream.Graph.branchRate, Leaf.strength, α_eq s L hc p he, tip, ite_eq_right he]

theorem radialCost_eq (s L : ℝ) (hc : Covers G X Y) (p : Profile N V E)
    (he : e ∉ Y) :
    G.radialCost s (change G s L X Y p) e = G.radialCost s p e := by
  obtain ⟨hu,hv⟩ := outside hc he
  simp only [Stream.Graph.radialCost, Stream.Graph.exterior, A_eq G s L Y p hu,
    A_eq G s L Y p hv, origin_eq G s L Y p hu, origin_eq G s L Y p hv,
    α_eq s L hc p he, center, tip, ite_eq_right he, add_zero]

theorem α_reserve (G : Graph N V E) (hL : 4 ≤ L) (X : Finset V)
    (hp : Positive p) (hg : Good s L Y p) (he : e ∈ Y) (l o : Bool) :
    G.α p l (e,o) + ‖G.A (change G s L X Y p).1.1 (Leaf.corner G.u G.v (e,o)) l‖ *
        (L⁻¹ / 2) ≤ G.α (change G s L X Y p) l (e,o) := by
  let R := p.1.2 (e,l)
  let i := Leaf.corner G.u G.v (e,o)
  let A := ‖G.A p.1.1 i l‖
  let B := ‖G.A (change G s L X Y p).1.1 i l‖
  have h1 := mul_le_mul_of_nonneg_left (reserve hL (hg.1 e he l)) (show 0 ≤ A from norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (origin_lower G s hL X Y p i l)
    (add_nonneg (hp.1 (e,l)).le (half_pos (inv_cutoff hL).1).le)
  simp only [Stream.Graph.α, center, ite_eq_left he]
  change A * R + B * (L⁻¹ / 2) ≤ B * (R + L⁻¹)
  change A * R ≤ A * ((1 - L⁻¹ ^ 6) * (R + L⁻¹ / 2)) at h1
  change (1 - L⁻¹ ^ 6) * A * (R + L⁻¹ / 2) ≤ B * (R + L⁻¹ / 2) at h2
  linarith only [h1,h2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end

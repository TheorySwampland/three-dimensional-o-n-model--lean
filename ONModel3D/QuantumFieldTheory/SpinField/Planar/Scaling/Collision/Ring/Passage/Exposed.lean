module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Definition

/-! Uniform cost of exposing a negative inner leg. Its own weight uses
the inner radius u. A connection to an exterior source or an active
field uses the prescribed separation scale δ. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian Replica
open Free (Legs)
open Harmonic.Spatial (point)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
    {Δ C M T η δ u : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {R : Finset ℝ}

theorem Plan.exposed (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hR : ∀ v ∈ R, 0 < v)
    (hδ : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {X Y : List Site} {d : ℕ},
      Range R b → Passage n r D b δ u P N X Y →
      P.length + X.length ≤ d → N.length + Y.length ≤ d →
        Gate.Exposed ν |fields D z n t| (leftUnit z n) (fun j => rightUnit z Δ n (r j))
          (fun _ => leftUnit z n) (budget z Δ n b) d (rightUnit z Δ n δ)
          (leftUnit z n) (rightUnit z Δ n u) P N X Y := by
  filter_upwards [hp.access h hg hR,edge_quarter h hg hδ,hp.active_region z]
    with n ha he hf b P N X Y d hb hx hP hN
  have hleft := leftUnit_pos z n
  have hright := rightUnit_pos z Δ n hδ
  have hlink (i j : Site) (hij : δ/4 ≤ dist (point n i) (point n j)) :
      Free.edge ν i j ≤ leftUnit z n * rightUnit z Δ n δ :=
    (he i j hij).trans (div_le_self (mul_pos hleft hright).le (by norm_num))
  exact {
    hr := hright.le
    hA := hleft.le
    hB := (rightUnit_pos z Δ n hu).le
    lenP := hP
    lenN := hN
    access := ha hb hx.front
    plus := fun _ _ => le_rfl
    minus := fun j hj => mul_le_mul_of_nonneg_left
      (factor_antitone (by linarith only [h.lower] : 0 < Δ) hu (hx.size j hj)) hleft.le
    leg := fun i hi ht j hj => hlink _ _ (hx.leg i hi ht j hj)
    field := fun k i hi j hj => hlink _ _ (hx.field k _ (hf k i hi) j hj) }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

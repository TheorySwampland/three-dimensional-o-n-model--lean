module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Direction
import Mathlib.Tactic

/-! A radial partial derivative lifts to the corresponding Cartesian
coordinate derivative through one coordinate update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Function Filter
open Leaf (Side)
open scoped Topology

variable {N : ℕ+} {V E : Type} [DecidableEq E] (G : Graph N V E) (q : Base N V E)
    {s : ℝ} {x : Space E} {i : Side E}

theorem update_true (s : ℝ) (x : Space E) (i : Side E) (l : Fin 2) (r : ℝ) :
    G.T q s (update x (axis i l) r) true =
      update (G.T q s x true) i (G.T q s (update x (axis i l) r) true i) := by
  funext a
  by_cases ha : a = i
  · subst a
    rw [update_self]
  have he (k : Fin 2) : ((a,true),k) ≠ axis i l := by simp [axis,ha]
  rw [update_of_ne ha]
  simp only [Graph.T, Graph.Z, point, update_of_ne (he _)]

theorem update_false (s : ℝ) (x : Space E) (i : Side E) (l : Fin 2) (r : ℝ) :
    G.T q s (update x ((i,false),l) r) true = G.T q s x true := by
  funext a
  simp [Graph.T, Graph.Z, point]

theorem radial_derivative (hp : 0 < G.T q s x true i) (l : Fin 2)
    {F : (Side E → ℝ) → ℝ} {d : ℝ} (h : Leaf.HasPartial F d (G.T q s x true) i) :
    HasDerivAt (fun r => F (G.T q s (update x (axis i l) r) true))
      (d * part (unit G q s x i) l) (x (axis i l)) := by
  let a (r : ℝ) := G.T q s (update x (axis i l) r) true i
  let f (t : ℝ) := F (update (G.T q s x true) i t)
  have hd : HasDerivAt f d (a (x (axis i l))) := by
    unfold a
    rw [update_eq_self]
    exact h
  refine (hd.comp _ (update_radius G q hp l)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun r => congrArg F (update_true G q s x i l r)

theorem unit_radial_derivative (hp : 0 < G.T q s x true i) (l : Fin 2)
    {F : (Side E → ℝ) → ℝ} {d : ℝ} (h : Leaf.HasPartial F d (G.T q s x true) i) :
    let T := G.T q s x true
    let e := part (unit G q s x i) l
    HasDerivAt (fun r => part (unit G q s (update x (axis i l) r) i) l *
      F (G.T q s (update x (axis i l) r) true))
      ((1 - e^2) / T i * F T + e^2 * d) (x (axis i l)) := by
  intro T e
  refine ((update_unit G q hp l).mul (radial_derivative G q hp l h)).congr_deriv ?_
  rw [update_eq_self]
  unfold e T
  ring

variable [Fintype E]

theorem inside_update (hs : 0 < s) (hT : Leaf.Pos (G.T q s x true)) (j : Index E) :
    ∀ᶠ r in 𝓝 (x j), Inside G (q,s,update x j r) := by
  have hh : Inside G (q,s,x) := ⟨hs,hT⟩
  have he : Continuous (fun r => (q,s,update x j r)) := by fun_prop
  have hp := he.tendsto (x j)
  rw [update_eq_self] at hp
  exact hp.eventually hh.nearby

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end

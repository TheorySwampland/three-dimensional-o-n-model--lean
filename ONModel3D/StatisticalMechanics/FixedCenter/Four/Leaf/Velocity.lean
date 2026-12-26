module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Continuity

/-! Continuity of the velocities and pointwise loss under perturbation
of the data, including a moving time and set of leaf radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable {X : Type*} [TopologicalSpace X] {x : X}
  {α T : X → Side E → ℝ} {s : X → ℝ} {t : X → E → ℝ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace RegularAt

variable (h : RegularAt α t s T x)
include h

theorem w_cont (u v : E → V) (i : Side E) :
    ContinuousAt (fun y => w u v (α y) (t y) (s y) (T y) i) x :=
  (h.terminal_cont u v i).div ((continuous_apply i).continuousAt.comp h.radius) (h.inside i).ne'

theorem z_cont (u v : E → V) (i : Side E) :
    ContinuousAt (fun y => z u v (α y) (t y) (s y) (T y) i) x :=
  (h.central_cont u v i).div ((continuous_apply i).continuousAt.comp h.radius) (h.inside i).ne'

theorem drift_cont (u v : E → V) (i : Side E) :
    ContinuousAt (fun y => drift u v (α y) (t y) (s y) (T y) i) x :=
  (continuousAt_const.add (h.K_cont u v i)).div
    ((continuous_apply i).continuousAt.comp h.radius) (h.inside i).ne'

theorem dissipation_cont (u v : E → V) (i : Side E) :
    ContinuousAt (fun y => dissipation u v (α y) (t y) (s y) (T y) i) x := by
  simp_rw [dissipation_eq]
  exact continuousAt_const.mul (((h.w_cont u v i).pow _).sub ((h.z_cont u v i).pow _))

theorem spaceRate_cont (u v : E → V) (i : Side E) :
    ContinuousAt (fun y => spaceRate u v (α y) (t y) (s y) (T y) i) x := by
  have hr := (continuous_apply i).continuousAt.comp h.radius
  exact (((continuousAt_const.add (h.K_cont u v i)).add (h.C_cont u v i)).div hr
    (h.inside i).ne').sub (hr.div h.time h.pos.ne')

end RegularAt

def region (E : Type) := Set.Ioi (0:ℝ) ×ˢ {T : Side E → ℝ | Pos T}

omit [DecidableEq E] in
theorem pos_open : IsOpen {T : Side E → ℝ | Pos T} := by
  have he : {T : Side E → ℝ | Pos T} = ⋂ i, {T | 0 < T i} := by ext T; simp [Pos]
  rw [he]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply _)

omit [DecidableEq E] in
theorem region_open : IsOpen (region E) := isOpen_Ioi.prod pos_open

omit [Fintype E] [DecidableEq E] in
theorem regular_point {a : Side E → ℝ} (ha : 0 ≤ a) (b : E → ℝ)
    {p : ℝ × (Side E → ℝ)} (hp : p ∈ region E) :
    RegularAt (fun _ => a) (fun _ => b) Prod.fst Prod.snd p :=
  ⟨continuousAt_const, continuousAt_const, continuous_fst.continuousAt,
    continuous_snd.continuousAt, ha, hp.1, hp.2⟩

theorem continuousOn_gradient (u v : E → V) {a : Side E → ℝ} (ha : 0 ≤ a)
    (b : E → ℝ) (i : Side E) :
    ContinuousOn (fun p => partialD (gain u v a b p.1) p.2 i) (region E) := by
  have he : ContinuousOn (fun p => w u v a b p.1 p.2 i + z u v a b p.1 p.2 i) (region E) :=
    fun _ hp => (((regular_point ha b hp).w_cont u v i).add
      ((regular_point ha b hp).z_cont u v i)).continuousWithinAt
  exact he.congr fun _ hp => gradient u v ha b hp.1 hp.2 i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end

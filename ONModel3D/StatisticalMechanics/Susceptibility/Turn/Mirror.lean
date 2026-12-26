module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Axis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Side

/-! Transport the existing site and bond reflections of a prism to the cubic
torus. A translation puts a specified pair of time layers opposite each other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open PhaseDiagram.Threshold
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (Mirror step)

section Pull

variable {T U : Type} [AddCommGroup T] [AddCommGroup U]
  {p : Site →+ T} {q : Site →+ U} {d : Fin 3}

theorem step_sub {e : T ≃ U} {ι : Fin 3 → Fin 3}
    (he : ∀ x i, e (x + step p i) = e x + step q (ι i)) (x : T) (i : Fin 3) :
    e (x - step p i) = e x - step q (ι i) := by
  rw [eq_sub_iff_add_eq, ← he, sub_add_cancel]

/-- Transfer a reflection along a change of coordinates that maps positive
steps to positive steps. -/
def pull (e : T ≃ U) (ι : Fin 3 → Fin 3) (hi : Function.Injective ι)
    (he : ∀ x i, e (x + step p i) = e x + step q (ι i)) (R : Mirror q (ι d)) :
    Mirror p d where
  map x := e.symm (R.map (e x))
  involutive x := by simp only [e.apply_symm_apply, R.involutive (e x), e.symm_apply_apply]
  lateral x i h := by
    apply e.injective
    rw [e.apply_symm_apply, he, he, e.apply_symm_apply, R.lateral _ _ (hi.ne h)]
  normal x := by
    rw [eq_sub_iff_add_eq]
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply, he, R.normal, sub_add_cancel]
  half := e ⁻¹' R.half
  cover x := by
    simp only [Set.mem_preimage, e.apply_symm_apply]
    exact R.cover _
  fixed x hx hy := by
    apply e.injective
    simp only [Set.mem_preimage, e.apply_symm_apply] at hx hy ⊢
    exact R.fixed _ hx hy
  share x i := R.share (e x) (ι i)
  inside x i h := by
    simp only [Set.mem_preimage, he]
    exact R.inside _ _ h
  lateral_share x i h := by
    rw [e.apply_symm_apply]
    exact R.lateral_share _ _ (hi.ne h)
  normal_share x h := by
    have hh : e x + step q (ι d) ≠ R.map (e x) := by
      intro ha
      apply h
      exact e.injective (by rw [he, e.apply_symm_apply, ha])
    rw [step_sub he, e.apply_symm_apply]
    exact R.normal_share _ hh
  joined_share x h := by
    have hh := congrArg e h
    rw [he, e.apply_symm_apply] at hh
    rw [step_sub he, e.apply_symm_apply]
    exact R.joined_share _ hh

end Pull

variable {L : Side}

/-- Properties of the reflection used to correlate layers `s` and `t`. -/
structure Across (s t : ZMod L.val) (R : Mirror (project L) 2) : Prop where
  first : ∀ x, R.map x 0 = x 0
  second : ∀ x, R.map x 1 = x 1
  time : ∀ x, R.map x 2 = s + t - x 2
  half : ∀ x, x 2 = s → x ∈ R.half

/-- Put time in the first slot of the prism. -/
def along (b : ZMod L.val) : Cube L ≃ ZMod L.val × ZMod L.val × ZMod L.val where
  toFun x := (x 2 - b, x 1, x 0)
  invFun y := ![y.2.2, y.2.1, y.1 + b]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv y := by simp

/-- Put time in the second slot of the prism. -/
def across (b : ZMod L.val) : Cube L ≃ ZMod L.val × ZMod L.val × ZMod L.val where
  toFun x := (x 0, x 2 - b, x 1)
  invFun y := ![y.1, y.2.2, y.2.1 + b]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv y := by simp

theorem along_step (b : ZMod L.val) (x : Cube L) (i : Fin 3) :
    along (L := L) b (x + step (project L) i) =
      along (L := L) b x + step (prismMap L.val L.val) (![2,1,0] i) := by
  fin_cases i <;> simp [along, step, project_step, prismMap, add_sub_right_comm]

theorem across_step (b : ZMod L.val) (x : Cube L) (i : Fin 3) :
    across (L := L) b (x + step (project L) i) =
      across (L := L) b x + step (prismMap L.val L.val) (![0,2,1] i) := by
  fin_cases i <;> simp [across, step, project_step, prismMap, add_sub_right_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end

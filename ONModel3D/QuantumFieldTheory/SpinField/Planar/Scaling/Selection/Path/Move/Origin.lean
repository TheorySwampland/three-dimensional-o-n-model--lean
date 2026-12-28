module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Truncation
import Mathlib.Tactic.Abel

/-! Choose the origin of the displaced column to be the actual
increment between successive visits. Only scalar accuracy at the
actual letter displacement is needed. All positive degrees keep the
same secant representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {u : Family ι X X} {d : ι → E}

open Secant

def atOrigin (p : Family ι X E) (d : ι → E) : Family ι X E :=
  fun i => p i + constFormalMultilinearSeries ℝ X (d i - origin (p i))

theorem atOrigin_eq (p : Family ι X E) (d : ι → E) (i : ι) :
    origin (atOrigin p d i) = d i := by
  change origin (p i) + (d i - origin (p i)) = _
  abel

theorem atOrigin_close (hp : BoundedCoeff l p)
    (h : ∀ N : ℕ, (fun i => d i - origin (p i)) =O[l] fun i => a i ^ N) :
    BoundedCoeff l (atOrigin p d) ∧ Close l a (atOrigin p d) p := by
  let c := fun i => constFormalMultilinearSeries ℝ X (d i - origin (p i))
  have hc : BoundedCoeff l c := by
    intro n
    cases n with
    | zero =>
      have h₀ := h 0
      simp only [pow_zero] at h₀
      refine (IsBigO.of_norm_le fun i => ?_).trans h₀.norm_left
      exact (ContinuousMultilinearMap.curry0_norm (c i 0)).symm.le
    | succ n =>
      simp only [c, constFormalMultilinearSeries_apply_succ]
      exact isBigO_zero _ _
  refine ⟨bounded_add hp hc, ?_⟩
  intro n N
  cases n with
  | zero =>
    have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
    simp only [pow_zero, mul_one]
    refine ((h N).comp_tendsto ht).congr_left fun z => ?_
    have he : (fun _ : Fin 0 => z.2) = fun _ => (0:X) := Subsingleton.elim _ _
    rw [he]
    exact congrArg (fun b => b - origin (p z.1)) (atOrigin_eq p d z.1).symm
  | succ n =>
    simp only [atOrigin, FormalMultilinearSeries.add_apply,
      constFormalMultilinearSeries_apply_succ, add_zero, sub_self]
    exact isBigO_zero _ _

theorem jet_at_zero (p : Family ι X E) (m : ℕ) (s : ι) :
    jet p m (fun _ => 0) s = origin (p s) := by
  have he (j : ℕ) : term p (j+1) (fun _ => 0) s = 0 :=
    (p s (j+1)).map_coord_zero 0 rfl
  rw [jet_eq_sum, sum_range_succ']
  simp only [he, sum_const_zero, zero_add]
  rfl

theorem step [CompleteSpace E] (hp : BoundedCoeff l p) (hu : BoundedCoeff l u)
    (h₀ : (fun s => origin (u s)) =O[l] a) (ha : PositiveScale l a)
    (hx : ∀ᶠ s in l, origin (u s) = x s)
    (h : ∀ N : ℕ, ∀ᶠ m in atTop,
      (fun i => jet p m x i - (origin (p i) + d i)) =O[l] fun i => a i ^ N) :
    ∃ b : Family ι X E, BoundedCoeff l b ∧ Step l a p u b ∧ ∀ s, origin (b s) = d s := by
  let q := Series.apply (slope p u a) u
  have hn := ha.pos.mono fun _ hi => hi.le
  have hb := apply_bounded (slope_bound hp (Order.one hu h₀) ha.zero) hu
  have hd (N : ℕ) : (fun i => d i - origin (q i)) =O[l] fun i => a i ^ N := by
    have he := Secant.evaluate hp hu h₀ ha.zero hn tendsto_id
      (tendsto_const_nhds (x := (0:X))) 0 N
    obtain ⟨m,hm,hi⟩ := (he.and ((tendsto_add_atTop_nat 1).eventually (h N))).exists
    change (fun s => jet q 0 (fun _ => 0) s - translated p u 0 m (fun _ => 0) s)
      =O[l] error (fun _ => 0) a 0 N at hm
    rw [show error (fun _ : ι => (0:X)) a 0 N = (fun i => a i ^ N) by
      funext i; simp [error]] at hm
    refine (hm.add hi).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hx] with i hx'
    change -(jet q 0 (fun _ => 0) i - (jet p (m+1)
      (fun s => 0 + jet u 0 (fun _ => 0) s) i - jet p (m+1) (fun _ => 0) i) +
      (jet p (m+1) x i - (origin (p i) + d i))) = _
    simp only [jet_at_zero, zero_add]
    simp only [jet, hx']
    abel
  obtain ⟨hb',hc⟩ := atOrigin_close hb hd
  refine ⟨atOrigin q d, hb', ?_, atOrigin_eq q d⟩
  intro y hy m N
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have hs : Small (l ×ˢ ⊤) y (a ∘ Prod.fst) := ⟨hy, ha.zero.comp ht, ht.eventually hn⟩
  have eh := (hc.evaluate ht hy m N).trans (hs.speed_power m N)
  filter_upwards [Secant.evaluate hp hu h₀ ha.zero hn ht hy m N] with n hn'
  exact (eh.add hn').congr_left fun _ => sub_add_sub_cancel _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end

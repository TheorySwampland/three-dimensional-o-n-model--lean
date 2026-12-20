module

public import ONModel3D.StatisticalMechanics.LeeYang.TimeSign
public import ONModel3D.StatisticalMechanics.LeeYang.Curvature
public import ONModel3D.StatisticalMechanics.LeeYang.Transfer
public import ONModel3D.StatisticalMechanics.LeeYang.Multiple
public import ONModel3D.StatisticalMechanics.LeeYang.First
public import ONModel3D.StatisticalMechanics.LeeYang.Family

/-! There is no first collision. At a multiple root the lowest term is
hyperbolic in every direction of the ball, and the trace bound gives
the opposite sign to the monic remainder, continuity/cone-heat.md,
lines 49–87 and 121–122. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial

variable {ι E : Type*} [Fintype ι] [Fintype E] {d : ℕ} {P Q : MvPolynomial ι ℝ}
    {s : ι} {a b e : ι → ℝ} {v : E → ι → ℝ} {η τ : ℝ}

omit [Fintype ι] in
theorem directions_zero (hb : b s = 0) (hv : ∀ i, v i s = 0)
    (ha : a ∈ directions b v) : a s = 0 := by
  obtain ⟨w,_,rfl⟩ := ha
  simp [Finset.sum_apply,hb,hv]

theorem strict_at_limit (hd : 2 ≤ d) (hP : P.IsHomogeneous d) (hs : Strict P b)
    (hb : b s = 0) (hv : ∀ i, v i s = 0) (hn : ∀ x ∈ directions b v, eval x P ≠ 0)
    (hη : 0 < η) (ht : (evolve d s b v η τ P).HyperbolicAt b)
    (hl : ∀ᶠ t in 𝓝[<] τ, Strict (evolve d s b v η t P) b) :
    Strict (evolve d s b v η τ P) b := by
  let H := evolve d s b v η τ P
  have hh : H.IsHomogeneous d := evolve_homogeneous s b v η τ hd hP
  have he (x : ι → ℝ) (hx : x s = 0) : eval x H = eval x P :=
    eval_evolve_of_zero d b v η τ P hx
  have hn' (x) (hx : x ∈ directions b v) : eval x H ≠ 0 :=
    (he x (directions_zero hb hv hx)).trans_ne (hn x hx)
  by_contra h
  obtain ⟨a,n,ha,hm⟩ := multiple_of_not_strict ht h
  have ha' := multiple_off_plane hP hs hb he ha (hm.symm ▸ Nat.le_add_left 2 n)
  have hu (x) (hx : x ∈ directions b v) : eval x (part H a (n+2)) ≠ 0 := by
    have hw := hyperbolic_move (by omega) hh ht (isCompact_directions b v)
      (convex_directions b v).isPreconnected hn' (self_mem_directions b v) hx
    exact (hyperbolic_part_of_direction hh ht hm hw).1
  have hw := wave_pos (Nat.le_add_left 2 n) (part_homogeneous H a (n+2))
    (hyperbolic_part hh ht hm) hu hη
  have hbad := time_sign hd hP hs.1.1 hb hv hl ht hm
  rw [mul_left_comm] at hbad
  exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero ha')) hw).not_ge hbad

theorem strict_evolve (hd : 2 ≤ d) (hP : P.IsHomogeneous d) (hs : Strict P b)
    (hb : b s = 0) (hv : ∀ i, v i s = 0) (hn : ∀ x ∈ directions b v, eval x P ≠ 0)
    (hη : 0 < η) (hτ : 0 ≤ τ) :
    Strict (evolve d s b v η τ P) b := by
  refine strict_of_no_first (F := fun t => evolve d s b v η t P) (d := d)
    (by omega) (fun t => evolve_homogeneous s b v η t hd hP) ?_ ?_ ?_ ?_ hτ
  · exact continuous_evolve s v (F := fun _ : ℝ => P) (B := fun _ => b) (U := fun _ => η)
      (T := fun t => t) hd (fun _ => hP) (P.continuous_eval.comp continuous_snd)
      continuous_const continuous_const continuous_id'
  · exact fun t => (eval_evolve_of_zero d b v η t P hb).trans_ne hs.1.1
  · rwa [evolve_zero]
  · exact fun _ _ ht hl => strict_at_limit hd hP hs hb hv hn hη ht hl

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end

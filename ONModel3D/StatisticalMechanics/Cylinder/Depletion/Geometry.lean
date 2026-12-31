module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Link.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Loss
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Pairwise

/-! Lift the levels to a cube before summing their changes. The free
comparison is made inside one finite window on which the quotient is
injective, including every endpoint of the long steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open PhaseDiagram Stiffness
open Sign (level m interaction interaction_symm abs_m_le)

variable {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
    {β h t : ℝ} {n d : ℕ} {p : Site →+ I} {a : I → ℝ} {x y : Site}

def height (β h t : ℝ) (p : Site →+ I) (i : I) (a : I → ℝ) (x : Site) :=
  level (interaction β p) (fun _ => h) t (i+p x) a

def variation (β h t : ℝ) (p : Site →+ I) (i : I) (n : ℕ) (a : I → ℝ) :=
  ∑ x ∈ Typical.cube n, ∑ y ∈ Typical.cube n, |height β h t p i a x - height β h t p i a y|

theorem continuous_height (β h t : ℝ) (p : Site →+ I) (i : I) (x : Site) :
    Continuous fun a => height β h t p i a x := Sign.continuous_level _ _

theorem continuous_variation (β h t : ℝ) (p : Site →+ I) (i : I) (n : ℕ) :
    Continuous (variation β h t p i n) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    ((continuous_height ..).sub (continuous_height ..)).abs

theorem price_comm (β t : ℝ) (n : ℕ) (a : Site → ℝ) (x y : Site) :
    price β t n a x y = price β t n a y x := by
  rw [price,price,Stem.clipped,Stem.clipped,Stem.freeBox_comm,add_right_comm]

theorem height_le (hβ : 0 < β) (hh : 0 < h) (ht : 0 ≤ t)
    (hp : Set.InjOn p (box (5*n) : Set Site)) (ha : a ∈ Set.Icc 0 1)
    (i : I) (hx : x ∈ box (5*n)) (hy : y ∈ box (5*n)) :
    height β h t p i a x - height β h t p i a y ≤ price β t n (read p i a) x y := by
  have hm : m (interaction β p) (fun _ => h) a (i+p y) ≤ 1 :=
    (le_abs_self _).trans ((abs_m_le (interaction_symm β p) _ _).trans
      ((abs_of_nonneg (ha.1 _)).trans_le (ha.2 _)))
  exact clip_transfer ht hm ⟨ha.1 _,ha.2 _⟩ ⟨ha.1 _,ha.2 _⟩ (Stem.freeBox_le_one ..)
    (Link.result hβ hh hp ha i hx hy)

theorem step_le (hβ : 0 < β) (hh : 0 < h) (ht : 0 ≤ t)
    (hp : Set.InjOn p (box (5*n) : Set Site)) (ha : a ∈ Set.Icc 0 1)
    (hd : d ≤ n) (i : I) (k : Fin 3) :
    Stem.sweep (height β h t p i a) (box (3*n)) (Pi.single k (d:ℤ)) ≤
      bill β t n d k (read p i a) := by
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hx',hy⟩ := end_mem hd k hx
  rw [abs_sub_comm]
  exact abs_sub_le_iff.mpr ⟨height_le hβ hh ht hp ha i hx' hy,
    (height_le hβ hh ht hp ha i hy hx').trans_eq (price_comm ..)⟩

theorem variation_le (hβ : 0 < β) (hh : 0 < h) (ht : 0 ≤ t)
    (hp : Set.InjOn p (box (5*n) : Set Site)) (ha : a ∈ Set.Icc 0 1)
    (hd : 1 ≤ d) (hdn : d ≤ n) (i : I) :
    variation β h t p i n a ≤ (box (2*n)).card *
      ∑ k : Fin 3, ((2*n:ℝ) / d * bill β t n d k (read p i a) +
        (d:ℝ) * bill β t n 1 k (read p i a)) := by
  have hsub : Typical.cube n ⊆ box n := by
    intro x hx
    refine (Pressure.box_mem_iff ..).mpr fun j => ?_
    have := Typical.mem_cube.mp hx j
    omega
  have he (s : Finset Site) : move 0 s = s := by
    ext x
    simpa only [zero_add] using (mem_move (Λ := s) 0 x)
  have hsum := Stem.sum_pairs_le (height β h t p i a) 0 n hd
  rw [he,he] at hsum
  refine le_trans ?_ (hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_)
    (Nat.cast_nonneg _)))
  · refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => abs_nonneg _)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  intro k _
  have hu := step_le hβ hh ht hp ha (hd.trans hdn) i k
  rw [Nat.cast_one] at hu
  exact add_le_add (mul_le_mul_of_nonneg_left (step_le hβ hh ht hp ha hdn i k)
    (by positivity)) (mul_le_mul_of_nonneg_left hu (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
end

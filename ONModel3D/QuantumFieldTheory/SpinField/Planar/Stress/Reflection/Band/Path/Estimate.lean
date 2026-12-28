module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Partition

/-! Peel off each prescribed connection by iteration against a single comparison pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

open StatisticalMechanics MeasureTheory Filter
open scoped Topology
open Construction.WallGate

variable {Ω S T : Finset Site} {M : Model Ω S T} {p : Node Ω → ℝ}

variable {x z : Node Ω} {l : Requests Ω} {c δ : ℝ}

private def remainder (M : Model Ω S T) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n * ∏ e, Real.exp (rate M e)

private theorem source_error (M : Model Ω S T) (hc : 0 ≤ c)
    (hz : z.2.val ∈ S ∪ T) (h : ∀ q, Legal S T q → sum M q l ≤ c * sum M q []) (n : ℕ) :
    ∀ y q, Legal S T q → source M (rate M) y z l q ≤
      c * source M (rate M) y z [] q +
        remainder M n * source M (doubled (rate M)) y z [] q := by
  induction n with
  | zero =>
    intro y q hq
    refine (source_double M (rate_nonneg M) y z l hq).trans ?_
    rw [remainder, pow_zero, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg hc (source_nonneg M (rate_nonneg M) _ _ _ hq))
  | succ n ih =>
    intro y q hq
    by_cases he : y = z
    · subst y
      refine (terminal_le M hq hz (h q hq)).trans (le_add_of_nonneg_right ?_)
      have hd : 0 ≤ doubled (rate M) := fun e => mul_nonneg zero_le_two (rate_nonneg M e)
      exact mul_nonneg (by unfold remainder; positivity) (source_nonneg M hd z z [] hq)
    have hh : 2 * remainder M (n+1) = remainder M n := by
      rw [remainder, remainder, pow_succ]
      ring
    apply reduce_error M he hq
    rwa [hh]

theorem peel (M : Model Ω S T) (hc : 0 ≤ c) (hp : Legal S T p)
    (hx : x.2.val ∈ S ∪ T) (hz : z.2.val ∈ S ∪ T) (hne : x ≠ z)
    (h : ∀ q, Legal S T q → sum M q l ≤ c * sum M q []) :
    sum M p ((x,z) :: l) ≤ c * sum M p [(x,z)] := by
  apply unmark M hp hx hne l
  have ht : Tendsto (remainder M) atTop (𝓝 0) := by
    simpa only [zero_mul] using!
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const (∏ e, Real.exp (rate M e))
  have hh := (ht.mul_const (source M (doubled (rate M)) x z [] p)).const_add
    (c * source M (rate M) x z [] p)
  rw [zero_mul, add_zero] at hh
  exact ge_of_tendsto hh (Eventually.of_forall fun n => source_error M hc hz h n x p hp)

/-- A request uses a single color at opposite ends of the network. -/
def Across (S T : Finset Site) (a : Node Ω × Node Ω) : Prop :=
  a.1.1 = a.2.1 ∧ a.1.2.val ∈ S ∧ a.2.2.val ∈ T

theorem path_bound (h : OnePair Ω S T δ) (hd : Disjoint S T) (hδ : 0 ≤ δ)
    (M : Model Ω S T) (l : Requests Ω) (hl : ∀ a ∈ l, Across S T a) :
    ∀ p, Legal S T p → sum M p l ≤ δ ^ l.length * sum M p [] := by
  induction l with
  | nil => intro p _; simp
  | cons a l ih =>
    rintro p hp
    rcases a with ⟨⟨i,x⟩,⟨j,y⟩⟩
    have he : i = j ∧ x.val ∈ S ∧ y.val ∈ T := hl _ List.mem_cons_self
    obtain ⟨rfl, hx, hy⟩ := he
    have hh : (i,x) ≠ (i,y) := by
      intro e
      have hxy : x = y := congrArg Prod.snd e
      exact Finset.disjoint_left.mp hd hx (hxy.symm ▸ hy)
    have hu := peel M (pow_nonneg hδ l.length) hp
      (Finset.mem_union.mpr (.inl hx)) (Finset.mem_union.mpr (.inr hy)) hh
      (ih fun a ha => hl a (List.mem_cons_of_mem _ ha))
    rw [List.length_cons, pow_succ, mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left (sum_pair h M hp i hx hy) (pow_nonneg hδ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end

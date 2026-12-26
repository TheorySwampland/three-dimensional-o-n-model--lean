module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Pull
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Volume

/-! Disjointness of the windows is preserved when an ordinary label moves
to a marked cell. The coloured contraction hence applies at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Chain (Paint newton paint pullings)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {V : Type} {D g : ℕ} {x y : Cell} {f f' : Space → ℝ}

/-- The support and regularity conditions of one window. -/
structure Window (D : ℕ) (f : Space → ℝ) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ Metric.ball (0 : Space) ((4 * D + 1 : ℕ) : ℝ)

theorem bump_window (hx : x ∈ cube D g) : Window D (bump g x) := by
  have hb : tsupport (bump g x) ⊆ Metric.ball (0 : Space) ((4 * D + 1 : ℕ) : ℝ) := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right]
    push_cast
    linarith [room_norm hx (Capacity.tsupport_bump g x hp)]
  exact ⟨continuous_bump _ _, (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (hb.trans Metric.ball_subset_closedBall), hb⟩

theorem step_window (hx : x ∈ cube D g) (hf : Window D f) : Window D (step g x f) :=
  ⟨(continuous_bump _ _).mul (Hit.continuous_newton hf.cont hf.compact),
    (bump_window hx).compact.mul_right, tsupport_mul_subset_left.trans (bump_window hx).inside⟩

theorem bump_disjoint (g : ℕ) (h : 2 ≤ Tube.gap x y) :
    Disjoint (tsupport (bump g x)) (tsupport (bump g y)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨k, hk⟩ := exists_gap x y
  have h1 := Capacity.tsupport_bump g x hp k
  have h2 := Capacity.tsupport_bump g y hq k
  have h3 : (2 : ℝ) ≤ |(y k : ℝ) - x k| := by
    rw [← Int.cast_sub, ← Int.cast_abs, ← Nat.cast_natAbs, hk]
    exact_mod_cast h
  have hs := side_pos g
  change side g * x k ≤ p k ∧ p k ≤ side g * x k + side g at h1
  change side g * y k ≤ p k ∧ p k ≤ side g * y k + side g at h2
  rcases le_abs.mp h3 with h | h <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

variable {z : V → Cell} {c : V → ZMod 3} {S : Finset V}

/-- The two ends of the open path avoid each other and the remaining cells. -/
structure Free (g : ℕ) (z : V → Cell) (S : Finset V) (f f' : Space → ℝ) : Prop where
  cross : Disjoint (tsupport f) (tsupport f')
  left : ∀ v ∈ S, Disjoint (tsupport f) (tsupport (bump g (z v)))
  right : ∀ v ∈ S, Disjoint (tsupport f') (tsupport (bump g (z v)))

theorem Free.erase (h : Free g z S f f') (hz : Apart z) {v : V} (hv : v ∈ S) :
    Free g z (S.erase v) (step g (z v) f) f' :=
  ⟨(h.right _ hv).symm.mono_left tsupport_mul_subset_left, fun w hw =>
    (bump_disjoint g (hz v w (ne_of_mem_erase hw).symm)).mono_left tsupport_mul_subset_left,
    fun w hw => h.right w (mem_of_mem_erase hw)⟩

variable (E : Frame N)

theorem clean (hD : ∀ v, z v ∈ cube D g) (hc : ∀ v, c v ≠ 0) (hz : Apart z)
    (hf : Window D f) (hf' : Window D f') (hs : Free g z S f f') (a : ZMod 3) :
    Chain.Clean (4 * D + 1) (ordinary E a f :: ordinary E a f' ::
      S.toList.map fun v => tensor E (c v) (bump g (z v))) := by
  constructor
  · intro d hd
    simp only [List.mem_cons, List.mem_map, mem_toList] at hd
    rcases hd with rfl | rfl | ⟨v, _, rfl⟩
    · exact ⟨trivial, hf.cont, hf.compact, hf.inside⟩
    · exact ⟨trivial, hf'.cont, hf'.compact, hf'.inside⟩
    · have hv := bump_window (hD v)
      exact ⟨pure E (hc v) _, hv.cont, hv.compact, hv.inside⟩
  · simp only [List.pairwise_cons, List.forall_mem_cons, List.forall_mem_map, mem_toList,
      List.pairwise_map]
    exact ⟨⟨hs.cross, hs.left⟩, hs.right, S.nodup_toList.pairwise_of_forall_ne
      fun v _ w _ h => bump_disjoint g (hz v w h)⟩

theorem contract (hC : Chain.Colour i j ν) (hD : ∀ v, z v ∈ cube D g)
    (hc : ∀ v, c v ≠ 0) (hz : Apart z) (hf : Window D f) (hf' : Window D f')
    (hs : Free g z S f f') (a : ZMod 3) :
    Tendsto (fun R => mixed E i j ν D R g z c S a f f' -
      ((Hit.pair f' f : ℂ) * (∫ s, doubles E i j ν D R g z c S s ∂ν.toMeasure) +
      ∑ v ∈ S, Chain.coefficient i j ν R *
        (chi (c v) a * mixed E i j ν D R g z c (S.erase v) a (step g (z v) f) f'))) atTop
      (𝓝 0) := by
  refine (hC _ _ _ _ (clean E hD hc hz hf hf' hs a)).congr fun R => ?_
  rw [pull_ordinary]
  simp only [paint, mixed, List.map_cons, List.prod_cons, prod_doubles E D R g z c S.nodup_toList,
    toList_toFinset]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end

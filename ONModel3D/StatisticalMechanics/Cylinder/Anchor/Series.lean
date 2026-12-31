module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Coefficient
import Mathlib.Tactic

/-! The even field expansion converges after insertion of a marked
return as well. Doubling the field controls every omitted term by a
geometric factor, uniformly in all the amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness
open Filter
open scoped Topology

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

theorem trace_nonneg (hJ : ∀ i j, 0 ≤ J i j) (s : Finset V) (hf : ∀ x, 0 ≤ f x) (x : V → ℝ) :
    0 ≤ trace J s f x := by
  refine Finset.sum_nonneg fun i _ => Wick.path_nonneg hJ (fun k y => ?_) i x
  unfold Mark.pin
  split_ifs
  exacts [hf y,le_rfl]

theorem trace_add (J : V → V → ℝ) (s : Finset V) (hf : Continuous f) (hg : Continuous g) :
    trace J s (fun x => f x + g x) = fun x => trace J s f x + trace J s g x := by
  funext x
  simp only [trace,track_add J _ _ hf hg,Finset.sum_add_distrib]

theorem trace_mul (J : V → V → ℝ) (s : Finset V) (u : ℝ) (hf : Continuous f) :
    trace J s (fun x => u * f x) = fun x => u * trace J s f x := by
  funext x
  simp only [trace,track_const_mul J _ _ u hf, Finset.mul_sum]

theorem trace_mono (hJ : ∀ i j, 0 ≤ J i j) (s : Finset V) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x, f x ≤ g x) (x : V → ℝ) :
    trace J s f x ≤ trace J s g x := by
  have hh := trace_nonneg hJ s (f := fun y => g y + (-1) * f y) (fun y => by linarith [hle y]) x
  rw [trace_add (g := fun y => (-1) * f y) J s hg (continuous_const.mul hf),
    trace_mul J s (-1) hf] at hh
  linarith

theorem chain_scale (J : V → V → ℝ) (h : ℝ) (k : ℕ) (hf : Continuous f) :
    chain J h k f = fun x => (1/4:ℝ)^k * chain J (2*h) k f x := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    funext x
    rw [chain,ih,chain]
    simp only [track_const_mul J _ _ _ (continuous_chain k hf), ← Finset.mul_sum,pow_succ]
    ring

def truncation (J : V → V → ℝ) (h : ℝ) (m : ℕ) (x : V → ℝ) :=
  ∑ k ∈ Finset.range m, chain J h k (Wick.partition J) x

theorem continuous_truncation (m : ℕ) : Continuous (truncation J h m) :=
  continuous_finsetSum _ fun k _ => continuous_chain k Wick.continuous_partition

theorem coefficient_pos (hJ : ∀ i j, 0 ≤ J i j) (h : ℝ) (k : ℕ) (x : V → ℝ) :
    0 ≤ chain J h k (Wick.partition J) x :=
  chain_nonneg hJ k (fun _ => (Wick.partition_pos _).le) x

variable (hs : ∀ i j, J i j = J j i) (hJ : ∀ i j, 0 ≤ J i j)
include hs hJ

theorem truncation_bound (h : ℝ) (m : ℕ) (x : V → ℝ) :
    0 ≤ Sign.mass J (fun _ => h) x - truncation J h m x ∧
    Sign.mass J (fun _ => h) x - truncation J h m x ≤
      (1/4:ℝ)^m * Sign.mass J (fun _ => 2*h) x := by
  have ht (u : ℝ) : HasSum (fun k => chain J u (k+m) (Wick.partition J) x)
      (Sign.mass J (fun _ => u) x - truncation J u m x) :=
    (hasSum_nat_add_iff' m).mpr (chain_sum hs u x)
  refine ⟨sub_nonneg.mpr (sum_le_hasSum _ (fun k _ => coefficient_pos hJ h k x)
    (chain_sum hs h x)),?_⟩
  refine (hasSum_le ?_ (ht h) ((ht (2*h)).mul_left ((1/4:ℝ)^m))).trans ?_
  · intro k
    rw [chain_scale J h (k+m) Wick.continuous_partition]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) (coefficient_pos hJ (2*h) _ x)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Finset.sum_nonneg
    fun k _ => coefficient_pos hJ (2*h) k x)) (by positivity)

theorem trace_sum (s : Finset V) (h : ℝ) (x : V → ℝ) :
    HasSum (fun k => trace J s (chain J h k (Wick.partition J)) x)
      (trace J s (Sign.mass J (fun _ => h)) x) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun k => trace_nonneg hJ s (coefficient_pos hJ h k) x) _).mpr ?_
  have he (m : ℕ) : (∑ k ∈ Finset.range m, trace J s (chain J h k (Wick.partition J)) x) =
      trace J s (truncation J h m) x := by
    unfold truncation trace
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      (congrFun (track_sum J i i _ (fun k => continuous_chain (h := h) k
        (Wick.continuous_partition (J := J)))) x).symm
  simp only [he]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const
      (trace J s (Sign.mass J (fun _ => 2*h)) x)
  rw [zero_mul] at ht
  have hl := (tendsto_const_nhds (x := trace J s (Sign.mass J (fun _ => h)) x)).sub ht
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro m
    have hu : ∀ y, Sign.mass J (fun _ => h) y ≤ truncation J h m y +
        (1/4:ℝ)^m * Sign.mass J (fun _ => 2*h) y :=
      fun y => by linarith only [(truncation_bound hs hJ h m y).2]
    have hw := trace_mono hJ s (f := Sign.mass J (fun _ => h))
      (g := fun y => truncation J h m y + (1/4:ℝ)^m * Sign.mass J (fun _ => 2*h) y)
      Sign.continuous_mass ((continuous_truncation m).add
        (continuous_const.mul Sign.continuous_mass)) hu x
    rw [trace_add (g := fun y => (1/4:ℝ)^m * Sign.mass J (fun _ => 2*h) y)
      J s (continuous_truncation m) (continuous_const.mul Sign.continuous_mass),
      trace_mul J s _ Sign.continuous_mass] at hw
    linarith
  · intro m
    exact trace_mono hJ s (continuous_truncation _) Sign.continuous_mass
      (fun y => sub_nonneg.mp (truncation_bound hs hJ h m y).1) x

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end

module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Cube
import Mathlib.Tactic

/-! Embedding fixed boxes in a prism and reaching translated boxes by positive coordinate steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter
open PhaseDiagram (PeriodicConfig StationaryPeriod)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step step_zero step_one step_two)
open Cylinder.Periodic (T)

theorem cast_inj {a b : ℤ} {m : ℕ} (h : (b-a).natAbs < m)
    (he : (a : ZMod m) = b) : a = b := by
  have hd := ((ZMod.intCast_eq_intCast_iff _ _ m).mp he).dvd
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm

theorem identify {n l : ℕ} {x y : Site} (hn : l ≤ n)
    (hd : ∀ i, (y i - x i).natAbs < l) (he : prismMap n l x = prismMap n l y) : x = y := by
  funext i
  fin_cases i
  · exact cast_inj ((hd 0).trans_le hn) (congrArg Prod.fst he)
  · exact cast_inj (hd 1) (congrArg (fun t => t.2.1) he)
  · exact cast_inj (hd 2) (congrArg (fun t => t.2.2) he)

theorem cube_inj {n l k : ℕ} (hn : l ≤ n) (hk : k ≤ l) :
    Set.InjOn (prismMap n l) (cube k : Set Site) := by
  intro x hx y hy he
  apply identify hn _ he
  intro i
  have := mem_cube.mp hx i
  have := mem_cube.mp hy i
  omega

theorem eventual_inj {ι : Type*} {f : Filter ι} {l : ι → ℕ} {r : ℕ} (hr : 0 < r)
    (hl : Tendsto l f atTop) (S : Finset Site) :
    ∀ᶠ i in f, Set.InjOn (prismMap (r * l i) (l i)) (S : Set Site) := by
  have he : ∀ᶠ i in f, ∀ x ∈ S, ∀ y ∈ S, ∀ j, (y j - x j).natAbs < l i :=
    (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ =>
      eventually_all.mpr fun j => hl.eventually (eventually_gt_atTop _)
  exact he.mono fun _ h _ hx _ hy => identify (Nat.le_mul_of_pos_left _ hr) (h _ hx _ hy)

variable {N L : ℕ+} {n : ℕ} [NeZero n]
  {ρ : ProbabilityMeasure (PeriodicConfig N (T n L))} {B : Finset (T n L)} {b : ℝ}

theorem forward (hρ : StationaryPeriod ρ) (hb : 0 ≤ b)
    (h : ∀ i, cost ρ B (step (prismMap n L.val) i) ≤ b)
    {x y z k : ℕ} (hx : x ≤ k) (hy : y ≤ k) (hz : z ≤ k) :
    cost ρ B (x,y,z) ≤ 3 * k * b := by
  let v := step (prismMap n L.val)
  have he : ((x,y,z) : T n L) = x • v 0 + y • v 1 + z • v 2 := by
    unfold v
    rw [step_zero, step_one, step_two]
    ext <;> simp [nsmul_eq_mul]
  have h1 {a : ℕ} (ha : a ≤ k) (i : Fin 3) : cost ρ B (a • v i) ≤ k * b :=
    (cost_nsmul hρ B a _).trans ((mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg a)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hb))
  rw [he]
  refine (cost_add hρ _ _ _).trans ((add_le_add ((cost_add hρ _ _ _).trans
    (add_le_add (h1 hx 0) (h1 hy 1))) (h1 hz 2)).trans_eq ?_)
  ring

theorem forward_all (hρ : StationaryPeriod ρ) (hb : 0 ≤ b)
    (h : ∀ i, cost ρ B (step (prismMap n L.val) i) ≤ b)
    (hn : L.val ≤ n) (a : T n L) : cost ρ B a ≤ 3 * n * b := by
  have hc := forward hρ hb h (ZMod.val_lt a.1).le ((ZMod.val_lt a.2.1).le.trans hn)
    ((ZMod.val_lt a.2.2).le.trans hn)
  simpa using hc

theorem forward_corner (hρ : StationaryPeriod ρ) (hb : 0 ≤ b)
    (h : ∀ i, cost ρ B (step (prismMap n L.val) i) ≤ b)
    (k : ℕ) (a : Site) (ha : a ∈ cube 2) :
    cost ρ B (prismMap n L.val (k • a)) ≤ 3 * k * b := by
  have hn (j : Fin 3) : (k • a) j = (((k • a) j).toNat : ℤ) ∧ ((k • a) j).toNat ≤ k := by
    rw [Pi.smul_apply, nsmul_eq_mul]
    rcases corner ha j with hj | hj <;> simp [hj]
  let z (j : Fin 3) := ((k • a) j).toNat
  have he : prismMap n L.val (k • a) = ((z 0,z 1,z 2) : T n L) := by
    change (((k • a) 0 : ZMod n), ((k • a) 1 : ZMod L.val), ((k • a) 2 : ZMod L.val)) = _
    rw [(hn 0).1, (hn 1).1, (hn 2).1, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  rw [he]
  exact forward hρ hb h (hn 0).2 (hn 1).2 (hn 2).2


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end

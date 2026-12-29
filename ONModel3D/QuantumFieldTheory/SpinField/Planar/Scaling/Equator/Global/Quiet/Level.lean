module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Transport
import Mathlib.Tactic.Linarith

/-! The order of the two limits matters. First go far out in a fixed
table. Then let the choice of table tend to infinity. The reference
table bounds both tails after the transport delay. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set
open scoped Topology

/-- Each sufficiently fine fixed table has its own eventual bound. -/
def Bounded (M : ℕ → ℝ → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∃ A : ℝ, ∀ᶠ t in atTop, |M k t| ≤ A

/-- A common late level, with the time threshold allowed to depend
on the table and the tolerance. -/
def Level (M : ℕ → ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ t in atTop, |M k t - q| < ε

variable {M : ℕ → ℝ → ℝ} {T L e w : ℕ → ℝ} {D : ℝ}

/-- At a sufficiently late observation, one can compare back to the
same starting table both directly and after paying the entire delay. -/
theorem Bounded.uniform (hb : Bounded M) (ht : Window.Transport M T w D) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ᶠ t in atTop, |M k t| ≤ B := by
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp ht.cost _ zero_lt_one
  obtain ⟨N, hN⟩ := F.exists_nat_subset_range
  obtain ⟨i, hNi, hc, A, hi⟩ := ((eventually_ge_atTop N).and (ht.chain.and hb)).exists
  refine ⟨A + 1, ?_⟩
  filter_upwards [eventually_ge_atTop i] with k hk
  let u := D * ((k : ℝ) - i)
  have hd : Disjoint (Finset.Ico i k) F := by
    refine Finset.disjoint_left.mpr fun d hd hdF => ?_
    exact (Finset.mem_range.mp (hN hdF)).not_ge
      (hNi.trans (Finset.mem_Ico.mp hd).1)
  have hcost := hF _ hd
  rw [Real.norm_eq_abs] at hcost
  have hu : Tendsto (fun t : ℝ => t - u) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-u) (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)
  filter_upwards [eventually_ge_atTop (T k), hi, hu.eventually hi,
    hu.eventually_ge_atTop (T k)] with t htk hnow hprev hearly
  have hstep : M i (t - u) ≤ M k (t - u + u) + ∑ d ∈ Finset.Ico i k, w d :=
    (hc i k le_rfl hk _ hearly).2
  rw [sub_add_cancel] at hstep
  exact abs_le.mpr ⟨by linarith only [hstep, (abs_le.mp hprev).1, (abs_lt.mp hcost).2],
    ((hc i k le_rfl hk _ htk).1.trans (abs_le.mp hnow).2).trans (le_add_of_nonneg_right zero_le_one)⟩

private def levels (M : ℕ → ℝ → ℝ) : Set ℝ :=
  {a | ∀ᶠ k in atTop, ∀ᶠ t in atTop, a < M k t}

/-- A finite lower edge already exists before the endpoint comparison.
On each sufficiently fine table there are arbitrarily late observations
near this edge. -/
theorem Bounded.edge (hb : Bounded M) (ht : Window.Transport M T w D) :
    ∃ q : ℝ, (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ s in atTop, q - ε < M k s) ∧
      ∀ a : ℝ, q < a → ∀ᶠ k in atTop, ∃ᶠ s in atTop, M k s < a := by
  obtain ⟨A, hA⟩ := hb.uniform ht
  have hlo : (levels M).Nonempty := by
    refine ⟨-A - 1, hA.mono fun k hk => hk.mono fun t ht' => ?_⟩
    exact (sub_lt_self _ zero_lt_one).trans_le (abs_le.mp ht').1
  have hhi : BddAbove (levels M) := by
    refine ⟨A, fun x hx => ?_⟩
    obtain ⟨k, hk, hxk⟩ := (hA.and hx).exists
    obtain ⟨t, ht', hxt⟩ := (hk.and hxk).exists
    exact hxt.le.trans (abs_le.mp ht').2
  let q := sSup (levels M)
  have low (a : ℝ) (ha : q < a) : ∀ᶠ k in atTop, ∃ᶠ s in atTop, M k s < a := by
    obtain ⟨x, hx, hxa⟩ := exists_between ha
    have hfail : ¬ ∀ᶠ k in atTop, ∀ᶠ t in atTop, x < M k t :=
      fun h => hx.not_ge (le_csSup hhi (show x ∈ levels M from h))
    obtain ⟨i, hi, hchain⟩ := ((not_eventually.mp hfail).and_eventually ht.chain).exists
    filter_upwards [eventually_ge_atTop i] with k hk
    refine ((not_eventually.mp hi).and_eventually (eventually_ge_atTop (T k))).mono ?_
    intro s hs'
    exact ((hchain i k le_rfl hk s hs'.2).1.trans (le_of_not_gt hs'.1)).trans_lt hxa
  refine ⟨q, fun ε hε => ?_, low⟩
  obtain ⟨a, ha, hqa⟩ := exists_lt_of_lt_csSup hlo (sub_lt_self q hε)
  change ∀ᶠ k in atTop, ∀ᶠ s in atTop, a < M k s at ha
  exact ha.mono fun _ hk => hk.mono fun _ h => hqa.trans h

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K F O : Set X} {m : X → ℝ}

/-- The supremum of eventual lower levels is finite. Failure of
convergence gives high observations on every sufficiently fine table
by taking a still finer one and using angle order. -/
theorem level (hb : Bounded M) (ht : Window.Transport M T w D)
    (hs : Tables M T L e) (hc : Trajectory Y K) (hw : Quiet Y M T L F m)
    (hO : ∀ P ∈ F, O ∈ 𝓝 P) (hm : Nondecreasing Y F O m) :
    ∃ q : ℝ, Level M q := by
  obtain ⟨q, lower, low⟩ := hb.edge ht
  have upper (b : ℝ) (hb' : q < b) : ∀ᶠ k in atTop, ∀ᶠ s in atTop, M k s ≤ b := by
    by_contra hfail
    have high : ∀ᶠ k in atTop, ∃ᶠ s in atTop, b < M k s := by
      filter_upwards [ht.chain] with i hi
      obtain ⟨k, hk, hn⟩ := frequently_atTop.mp (not_eventually.mp hfail) i
      refine ((not_eventually.mp hn).and_eventually (eventually_ge_atTop (T k))).mono ?_
      intro s hs'
      exact (lt_of_not_ge hs'.1).trans_le (hi i k le_rfl hk s hs'.2).1
    obtain ⟨a, ha, hab⟩ := exists_between hb'
    obtain ⟨r, har, hrb⟩ := exists_between hab
    exact hs.no_drop hc hw hO hm har hrb (high.and (low a ha))
  refine ⟨q, fun ε hε => ?_⟩
  obtain ⟨b, hb', hbq⟩ := exists_between (lt_add_of_pos_right q hε)
  filter_upwards [upper b hb', lower ε hε]
    with k hu hl
  filter_upwards [hu, hl] with s hsu hsl
  exact abs_lt.mpr ⟨by linarith only [hsl], by linarith only [hsu, hbq]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

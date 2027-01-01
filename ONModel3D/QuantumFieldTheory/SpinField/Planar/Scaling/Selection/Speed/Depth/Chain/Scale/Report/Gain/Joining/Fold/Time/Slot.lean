module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Algebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series

@[expose] public section
noncomputable section

/-! Relative to an outer sphere in period u, the inner template
of the j-th marked arm is k*(j+1) periods earlier. The cost of
recovering that signed period is absorbed by the geometric tail. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

def index (k : ℕ) (u : ℤ) (j : ℕ) : ℤ := u - ↑(k*(j+1))

def back (k : ℕ) (u n : ℤ) := (u-n).toNat / k - 1

theorem back_index (hk : k ≠ 0) (u : ℤ) : Function.LeftInverse (back k u) (index k u) := by
  intro j
  rw [back,index,sub_sub_cancel,Int.toNat_natCast,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
  exact Nat.add_sub_cancel _ _

def factor (τ : ℝ) (u n : ℤ) (j : ℕ) : ℝ :=
  τ^u.natAbs * (1/2:ℝ)^j / τ^n.natAbs

theorem factor_bound (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hk : (1/2:ℝ) ≤ τ ^ k)
    (u : ℤ) (j : ℕ) : |factor τ u (index k u j) j| ≤ 2 := by
  have h := hτ.1
  have hn : (index k u j).natAbs ≤ u.natAbs + k*(j+1) := by
    simpa only [index,Int.natAbs_natCast] using Int.natAbs_sub_le u (↑(k*(j+1)))
  rw [factor,abs_of_pos (by positivity),div_le_iff₀ (pow_pos h _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h.le hτ.2.le hn) two_pos.le)
  rw [pow_add,pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hk (j+1))
      (pow_pos h _).le) two_pos.le)
  apply le_of_eq
  rw [pow_succ]
  ring

theorem recover_factor (hτ : 0 < τ) (u n : ℤ) (j : ℕ) (x : ℝ) :
    τ^n.natAbs * (τ^u.natAbs)⁻¹ * (factor τ u n j * x) = (1/2:ℝ)^j * x := by
  unfold factor
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Reindex by the actual signed period of the inner template.
Integers that do not occur receive exactly zero. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

def price (k : ℕ) (τ : ℝ) (u n : ℤ) : ℝ :=
  if index k u (back k u n) = n then factor τ u n (back k u n) else 0

theorem price_bound (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hk : (1/2:ℝ) ≤ τ ^ k) (u n : ℤ) :
    |price k τ u n| ≤ 2 := by
  unfold price
  split_ifs with he
  · exact (congrArg (fun m => |factor τ u m (back k u n)|) he).symm.trans_le
      (factor_bound hτ hk u (back k u n))
  rw [abs_zero]
  exact zero_le_two

theorem split_sum (hk : k ≠ 0) (hτ : 0 < τ) (u : ℤ) {f : ℕ → ℝ} {x : ℝ}
    (h : HasSum (fun j => (1/2:ℝ)^j * f j) x) :
    HasSum (fun n : ℤ => τ^n.natAbs * (τ^u.natAbs)⁻¹ * (price k τ u n * f (back k u n))) x := by
  have hb := back_index hk u
  refine (hb.injective.hasSum_iff ?_).mp ?_
  · intro n hn
    have he : index k u (back k u n) ≠ n := fun h' => hn ⟨_,h'⟩
    rw [price,ite_eq_right he,zero_mul,mul_zero]
  · refine h.congr_fun fun j => ?_
    rw [Function.comp_apply,price,hb j,ite_eq_left rfl]
    exact recover_factor hτ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! A signed-period decomposition keeps all test coordinates in
one Banach space. The sum recovers the normalized response for
every input, before evaluating its formula on physical tables. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

abbrev Slots (P : Type*) [MeasurableSpace P] := Table.Map (Wide × (ℤ × P))

structure Timed (F : Frame κ) {o : F.Tables} (τ : ℝ) (a : P → ℝ) (S : F.Quantity o P) where
  map : F.Tables → Slots P
  analytic : AnalyticAt ℝ map o
  sum : ∀ T u p, HasSum (fun n : ℤ => τ^n.natAbs * a p * map T (u,n,p)) (S.map T (u,p))

def cost (τ : ℝ) (e : P → ℤ) (p : P) : ℝ := (τ ^ (e p).natAbs)⁻¹

def locate (k : ℕ) (e : P → ℤ) (p : Wide × (ℤ × P)) :=
  (p.1,p.2.2,back k (e p.2.2) p.2.1)

def locatePrice (k : ℕ) (τ : ℝ) (e : P → ℤ) (p : Wide × (ℤ × P)) :=
  price k τ (e p.2.2) p.2.1

variable {e : P → ℤ}

theorem measurable_locate (k : ℕ) (he : Measurable e) : Measurable (locate k e) := by
  have h : Measurable fun q : ℤ × ℤ => back k q.1 q.2 := measurable_of_countable _
  have hp : Measurable fun p : Wide × (ℤ × P) => p.2.2 := measurable_snd.comp measurable_snd
  exact measurable_fst.prodMk (hp.prodMk
    (h.comp ((he.comp hp).prodMk (measurable_fst.comp measurable_snd))))

theorem measurable_locatePrice (k : ℕ) (τ : ℝ) (he : Measurable e) :
    Measurable (locatePrice k τ e) := by
  have h : Measurable fun q : ℤ × ℤ => price k τ q.1 q.2 := measurable_of_countable _
  exact h.comp ((he.comp (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd))

def assign (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hk : (1/2:ℝ) ≤ τ ^ k) (he : Measurable e) :
    Table.Map (Wide × (P × ℕ)) →L[ℝ] Slots P :=
  Flow.pullback (locate k e) (measurable_locate k he) (locatePrice k τ e)
    (measurable_locatePrice k τ he) zero_le_two fun _ => price_bound hτ hk _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Assign each summand of a half-discounted quantity to its own
period. The resulting table is analytic at exactly the same base. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {e : P → ℤ}

theorem normalized_half (T : Table.Map (Wide × (P × ℕ))) (u : Wide) (p : P) :
    HasSum (fun j : ℕ => (1/2:ℝ)^j * T (u,p,j))
      (∫ j : ℕ, (1/2:ℝ)^j * (1 * T (u,p,j)) ∂Measure.count) := by
  have h : Summable fun j : ℕ => (1/2:ℝ)^j * T (u,p,j) := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right ‖T‖) fun j => ?_
    rw [norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^j)]
    exact mul_le_mul_of_nonneg_left (Table.norm_eval_le T _) (by positivity)
  simp only [one_mul]
  rw [Flow.count_series h.hasSum]
  exact h.hasSum

def timedHalf (S : F.Quantity o (P × ℕ)) (c : Flow.Weight P)
    (hc : S.weight = c.pull Prod.fst measurable_fst)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hk : (1/2:ℝ) ≤ τ ^ F.long) (he : Measurable e) :
    Timed F τ (cost τ e) (Symbol.integral (Measure.count : Measure ℕ) S c hc
      (fun p => (1/2)^p.2) ((measurable_from_nat (f := fun j : ℕ => ((1/2:ℝ))^j)).comp
        measurable_snd) zero_le_two (fun _ => Frame.half_integrable) fun _ => Frame.half_integral) where
  map := fun T => assign hτ hk he (S.map T)
  analytic := ((assign hτ hk he).analyticAt _).comp S.analytic
  sum := fun T u p => split_sum F.long_pos hτ.1 (e p) (normalized_half (S.map T) u p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end

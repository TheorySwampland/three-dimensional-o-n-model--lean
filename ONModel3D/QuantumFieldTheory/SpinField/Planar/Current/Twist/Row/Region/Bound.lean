module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Select

/-! The plain grid alternative on an actual periodic graph, for
arbitrary radii. This comparison does not test any pair of labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal Scaling.Thermal.Length
open Bridge (response response_mono)
open Weak (ghost level erase)
open Weak.Choose (width)

variable {P : Side} {s t l L B : ℕ} {K : ℝ}

theorem cover (ht : 1 ≤ t) (hL : 6 ≤ L) (hl : 4 ≤ l) (hl' : l < L)
    (hw : width L * t ≤ s) (hB : 6 ≤ B)
    (hC : 54 * Critical.slidingConstant * Weak.Lower.expense ≤ B) (hb : B*t ≤ s)
    (hK : 0 ≤ K) (hP : 2*(4*s) < P.val) (htest : Uniform P K l t) :
    Uniform P (Jump.coverPrice L betaChi K s t) l s := by
  intro o S hS q hq a ha h hh u hv hv' f hf hf' hcap
  let Q := Source.table q u
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hq' : 0 ≤ Q := Source.table_nonneg hq.1 hv.le
  have hq₀ : Fresh (ball (4*s) o) (Q ∘ some) :=
    ⟨hq.1,hq.2.1,fun i h => hq.2.2 _ (ball_mono _ (Nat.mul_le_mul_right _ hl) h)⟩
  have hS' : Disjoint S (ball (4*s) o) := hS.mono_right (ball_mono _ (Nat.mul_le_mul_right _ hl))
  have h₀ := (Nat.mul_le_mul_right t hB).trans hb
  have h₁ := (Jump.widths hw).1
  have h₂ : position o a ∉ box (3*s) := fun h =>
    ha (ball_mono o (Nat.mul_le_mul_right s (show 3 ≤ l by omega)) (mem_iff.mpr h))
  have hf₀ := hf'.trans (mul_le_mul_of_nonneg_right (Jump.level_le hβ ht hB hC hb)
    (Real.sqrt_nonneg _))
  have heq : Weak.target (position o) 0 s = Source.physical (fun i => i ∈ ball s o) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      change (position o i - 0 ∈ box s) = _
      rw [sub_zero]
      exact propext mem_iff.symm
  rw [← heq]
  refine Jump.grid (r := Q) (graph P) a S hh (place o) (position o) hβ ht hL hw h₂
    (position_step (by omega : 2*(2*s+1) < P.val) o) hq' hK hf.le ?_
  rintro z hz (_|y) r he
  · exact False.elim he.entered.inside
  have hr : r none = 0 := by rw [he.clean]; simp [erase]
  rw [Jump.restore_table,Jump.physical_target,Jump.erase_mean _ _ _ _ hr]
  refine htest.field ht hP hl' hL h₁ hz hS' hq₀ he h hh u hv hv' f hf hf₀ ?_
  intro i hi
  have h₃ : Source.table (r ∘ some) (Q none) ≤ Q := by
    rw [← Jump.restore_table]
    exact (Jump.reset_nonneg hq' he.entered.nonnegative he.entered.decrease).2.1
  refine (response_mono _ h₃ _ _).trans (hcap _ ?_)
  exact mem_iff.mpr (Jump.tile_subset h₀ hz (Jump.mem_tile.mpr hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

/-! The two alternatives close the induction on arbitrary integer
radii. The labels need only be tested at dyadic inner radii with
a growing annulus and sufficient separation in susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side)
open Scaling.Thermal Scaling.Thermal.Length
open Critical (slidingConstant slidingConstant_pos)
open Weak (level level_sq)
open Weak.Lower (portion portion_pos allowance allowance_pos)
open Weak.Choose (width)
open Jump (portionInner portionInner_pos annulus premium premium_pos discount ceiling)

variable {s t l L B D : ℕ} {c d ξ H : ℝ}

private theorem delay (hc : 0 < c) (d ξ H : ℝ) (L D : ℕ) :
    ∃ a : ℕ, D ≤ a ∧ ∀ b : ℕ, ∃ A > (0:ℝ), ∀ K ≥ A, ∀ s t : ℕ,
      1 ≤ t → a*t ≤ s → s ≤ b*t → ceiling c d ξ H K L s t ≤ K := by
  have h₀ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  obtain ⟨a,ha,he⟩ := ((eventually_ge_atTop (D+1)).and
    (h₀.eventually_ge_atTop (discount c d ξ H L))).exists
  have h₁ := allowance_pos hc
  refine ⟨a,by omega,fun b => ⟨1 + 2/allowance c * (b:ℝ)^6,by positivity,?_⟩⟩
  intro K hK s t ht hs hb
  have hp : 0 < (a:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hr : (a:ℝ) ≤ (s:ℝ)/t := (le_div_iff₀ hq).mpr (by exact_mod_cast hs)
  have hu : (s:ℝ)/t ≤ b := (div_le_iff₀ hq).mpr (by exact_mod_cast hb)
  have hv : discount c d ξ H L ≤ ((s:ℝ)/t)^(1/6:ℝ) :=
    le_trans he (Real.rpow_le_rpow hp.le hr (by norm_num))
  have hw : 0 ≤ K := le_trans (by positivity) hK
  rw [ceiling,max_le_iff]
  refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 6)
    (by positivity)).trans ((le_add_of_nonneg_left zero_le_one).trans hK),?_⟩
  rw [Real.rpow_neg (by positivity)]
  refine mul_le_of_le_one_left hw ?_
  rw [← div_eq_mul_inv,div_le_one (Real.rpow_pos_of_pos (hp.trans_le hr) _)]
  exact hv

def separated (B L : ℕ) (s t : ℕ) : Prop :=
  2 * ((L:ℝ)+3)^2 * slidingConstant * X betaChi t ≤ portion B / 8 * X betaChi s

def LabelBound (ξ H : ℝ) (l L B : ℕ) : Prop :=
  ∀ M : ℕ, ∃ T : ℕ, ∀ j : ℕ, T ≤ 2^j → Jump.annulus betaChi (2^j) → ∀ s : ℕ,
    width L * 2^j ≤ s → B * 2^j ≤ s → s ≤ M*2^j → separated B L s (2^j) →
      ∀ᶠ P : Side in atTop, Labels P ξ H s (2^j) l L B

private theorem choose (hB : 6 ≤ B) (L : ℕ) (hD : 1 ≤ D) :
    ∃ M : ℕ, D ≤ M ∧ ∀ s : ℕ, M ≤ s →
      ∃ j : ℕ, D*2^j ≤ s ∧ s ≤ 2*M*2^j ∧
        ((∀ K ≥ (0:ℝ), Jump.coverPrice L betaChi K s (2^j) ≤ K) ∨
          Jump.annulus betaChi (2^j) ∧ separated B L s (2^j)) := by
  have hb := portion_pos (show 1 ≤ B by omega)
  have hw := premium_pos L
  let R := 16 * ((L:ℝ)+3)^2 * slidingConstant / portion B
  have hs := slidingConstant_pos
  obtain ⟨M,hM,h⟩ := Jump.select hD (show 0 ≤ 343 * premium L by positivity)
    (show 0 ≤ R by unfold R; positivity)
  refine ⟨M,hM,fun s h₀ => ?_⟩
  obtain ⟨j,hj,hs',he⟩ := h betaChi ⟨betaChi_pos,le_rfl⟩ s h₀
  refine ⟨j,hj,hs',?_⟩
  rcases he with he|⟨he,hh⟩
  · exact .inl (fun K hK => mul_le_of_le_one_left hK he)
  refine .inr ⟨he,?_⟩
  unfold R at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at hh
  unfold separated
  linarith only [hh]

private theorem initial (P : Side) (hl : 1 ≤ l) (ht : 1 ≤ t) (hs : t ≤ s) :
    Uniform P (343 * X betaChi s) l t := by
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  refine (finite P hl t).mono ?_
  refine (mul_le_mul_of_nonneg_right (Jump.tile_size ht).2 (sq_nonneg _)).trans ?_
  rw [level_sq hb]
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left
    (Scaling.Thermal.Length.mono hb hs) (by norm_num : (0:ℝ) ≤ 343))

private theorem iterate (hl : 4 ≤ l) (hl' : l < L) (hL : 6 ≤ L)
    (hB : 6 ≤ B) (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B)
    (he : ∀ t : ℕ, 1 ≤ t → 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤
      portionInner/2 * level betaChi t^2)
    (hH : 0 < H) (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (ha : LabelBound ξ H l L B) :
    ∃ K > (0:ℝ), ∀ s : ℕ, 1 ≤ s → ∀ᶠ P : Side in atTop, Uniform P K l s := by
  let b : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hc := portion_pos (show 1 ≤ B by omega)
  obtain ⟨D,hD,hprice⟩ := delay hc (Remote.factor portionInner) ξ H L (max (width L) B)
  obtain ⟨M,hM,hselect⟩ := choose hB L (show 1 ≤ D by omega)
  obtain ⟨A,hA,hbound⟩ := hprice (2*M)
  obtain ⟨T,hT⟩ := ha (2*M)
  let N := 2*M*(T+1)
  let K := max A (343 * X betaChi N)
  have hK : 0 < K := hA.trans_le (le_max_left ..)
  refine ⟨K,hK,?_⟩
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    by_cases hn : s ≤ N
    · exact Eventually.of_forall fun P => (initial P (by omega) hs hn).mono (le_max_right ..)
    have hN : M ≤ N := (by omega : M ≤ 2*M).trans (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨j,hj,hj',hchoice⟩ := hselect s (hN.trans (le_of_not_ge hn))
    have ht : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
    have hb : B*2^j ≤ s := (Nat.mul_le_mul_right _ ((le_max_right ..).trans hD)).trans hj
    have hw : width L * 2^j ≤ s := (Nat.mul_le_mul_right _ ((le_max_left ..).trans hD)).trans hj
    have h₀ := (Nat.mul_le_mul_right _ hB).trans hb
    have h₁ := ih (2^j) (by omega) ht
    have hp := Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(4*s)))
    rcases hchoice with hsmall|⟨hg,hy⟩
    · filter_upwards [hp,h₁] with P hP hh
      exact (cover ht hL hl hl' hw hB hC hb hK.le hP hh).mono (hsmall K hK.le)
    have hj'' : T ≤ (2:ℕ)^j := by
      have h₃ : (2*M)*(T+1) < (2*M)*2^j := (lt_of_not_ge hn).trans_le hj'
      exact le_trans (Nat.le_succ _) (Nat.lt_of_mul_lt_mul_left h₃).le
    have h₂ := hT j hj'' hg s hw hb hj' hy
    filter_upwards [hp,h₁,h₂,eventual_full s] with P hP hh hlabel hr
    have hi := Jump.annulus_inner (b := b) ht hg
    exact (jump ht hL hl hl' hw hB hC hb hi portionInner_pos (he _ ht) hH hK.le
      hξ hu hy hP hr hlabel hh).mono (hbound K (le_max_left ..) _ _ ht hj hj')

theorem LabelBound.estimate {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (ha : LabelBound ξ H l L B) (hν : IsFreeBoundaryState betaChi ν)
    (hl : 4 ≤ l) (hl' : l < L) (hL : 6 ≤ L)
    (hB : 6 ≤ B) (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B)
    (he : ∀ t : ℕ, 1 ≤ t → 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤
      portionInner/2 * level betaChi t^2)
    (hH : 0 < H) (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8) :
    RowEstimate ν := by
  obtain ⟨K,hK,h⟩ := iterate hl hl' hL hB hC he hH hξ hu ha
  exact ((tests hν hl hK h).root hν).estimate hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
end

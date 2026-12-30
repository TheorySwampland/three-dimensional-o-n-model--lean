module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Duo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Posterior
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Letters drawn from the letters of another sensor, cell by cell. A
function of the first letters and of the spins is averaged over the
first letters when the second letters and the spins are known. This
keeps local functions local and does not increase moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region)
open Spin (joint)
open Stress.Fixed.Gap.Report (Test)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

section
variable {Z B : Type} [Fintype Z] [Fintype B] {L : ℕ}

/-- The letters of O are drawn from the letters of D by the kernel T. -/
structure Under (D : Sensor Z 0 L) (O : Sensor B 0 L) (T : Z → B → ℝ) : Prop where
  nonneg : ∀ z b, 0 ≤ T z b
  total : ∀ z, ∑ b, T z b = 1
  read : ∀ σ i b, (O.read σ i).mass b = ∑ z, (D.read σ i).mass z*T z b

/-- The first letter of a cell when the second one and the spins are known. -/
def odds (D : Sensor Z 0 L) (O : Sensor B 0 L) (T : Z → B → ℝ) (σ : Ω) (i : Site) (b : B) (z : Z) : ℝ :=
  (D.read σ i).mass z*T z b/(O.read σ i).mass b

variable {D : Sensor Z 0 L} {O : Sensor B 0 L} {T : Z → B → ℝ}

theorem odds_nonneg (h : Under D O T) (σ : Ω) (i : Site) (b : B) (z : Z) : 0 ≤ odds D O T σ i b z :=
  div_nonneg (mul_nonneg ((D.read σ i).positive z).le (h.nonneg z b)) ((O.read σ i).positive b).le

theorem odds_total (h : Under D O T) (σ : Ω) (i : Site) (b : B) : ∑ z, odds D O T σ i b z = 1 := by
  simp only [odds]
  rw [← sum_div,← h.read,div_self ((O.read σ i).positive b).ne']

theorem odds_mul (σ : Ω) (i : Site) (b : B) (z : Z) :
    (O.read σ i).mass b*odds D O T σ i b z = (D.read σ i).mass z*T z b :=
  mul_div_cancel₀ _ ((O.read σ i).positive b).ne'

theorem odds_measurable (i : Site) (b : B) (z : Z) : Measurable fun σ => odds D O T σ i b z :=
  ((D.measurable i z).mul_const _).div (O.measurable i b)

theorem odds_congr {σ τ : Ω} {i : Site} (h : ∀ x ∈ tile 0 L i, σ x = τ x) (b : B) (z : Z) :
    odds D O T σ i b z = odds D O T τ i b z := by
  have h₁ : (D.read σ i).mass z = (D.read τ i).mass z := D.support i z fun x hx => h x hx
  have h₂ : (O.read σ i).mass b = (O.read τ i).mass b := O.support i b fun x hx => h x hx
  rw [odds,odds,h₁,h₂]

end

/-- Independent letters outside a smaller box can be summed out. -/
theorem sum_box {Z : Type} [Fintype Z] {m n : ℕ} (hm : m ≤ n) (β : Site → Z → ℝ)
    (hβ : ∀ i, ∑ z, β i z = 1) (Φ : Word Z m → ℝ) :
    ∑ x : Word Z n, (∏ i, β i.val (x i))*Φ (fun i => x ⟨i.val,Critical.Cut.box_subset hm i.property⟩) =
      ∑ y : Word Z m, (∏ i, β i.val (y i))*Φ y := by
  let e (x : Word Z n) : Word Z m := fun i => x ⟨i.val,Critical.Cut.box_subset hm i.property⟩
  have hy (y : Word Z m) : ∑ x : Word Z n with e x = y, ∏ i, β i.val (x i) = ∏ i, β i.val (y i) := by
    let γ (i : ↥(box n)) (z : Z) : ℝ :=
      if h : i.val ∈ box m then (if z = y ⟨i.val,h⟩ then β i.val z else 0) else β i.val z
    have h₁ (x : Word Z n) : ∏ i, γ i (x i) = if e x = y then ∏ i, β i.val (x i) else 0 := by
      by_cases hx : e x = y
      · rw [ite_eq_left hx]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i.val ∈ box m
        · have : x i = y ⟨i.val,hi⟩ := congrFun hx ⟨i.val,hi⟩
          simp [γ,hi,this]
        · simp [γ,hi]
      · rw [ite_eq_right hx]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
        refine prod_eq_zero (mem_univ ⟨i.val,Critical.Cut.box_subset hm i.property⟩) ?_
        have : x ⟨i.val,Critical.Cut.box_subset hm i.property⟩ ≠ y i := hi
        simp [γ,this]
    have h₂ := prod_univ_sum (fun _ : ↥(box n) => (univ : Finset Z)) γ
    rw [Fintype.piFinset_univ] at h₂
    rw [sum_filter,← sum_congr rfl fun x _ => h₁ x,← h₂]
    have h₃ (i : ↥(box n)) : ∑ z, γ i z = if h : i.val ∈ box m then β i.val (y ⟨i.val,h⟩) else 1 := by
      by_cases hi : i.val ∈ box m
      · simp [γ,hi]
      · simp [γ,hi,hβ]
    rw [prod_congr rfl fun i _ => h₃ i]
    symm
    refine prod_of_injOn (fun i : ↥(box m) => (⟨i.val,Critical.Cut.box_subset hm i.property⟩ : ↥(box n)))
      (fun a _ b _ h => Subtype.ext (congrArg (fun u : ↥(box n) => u.val) h)) (fun _ _ => mem_coe.mpr (mem_univ _))
      (fun i _ hi => ?_) fun i _ => ?_
    · exact dite_eq_right fun h => hi ⟨⟨i.val,h⟩,mem_coe.mpr (mem_univ _),rfl⟩
    · simp [i.property]
  rw [← sum_fiberwise univ e]
  refine sum_congr rfl fun y _ => ?_
  rw [← hy y,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← (mem_filter.mp hx).2]

variable {Z B : Type} [Fintype Z] [Fintype B] [Nonempty Z] {L m n : ℕ}
    {D : Sensor Z 0 L} {O : Sensor B 0 L} {T : Z → B → ℝ} {H G : (Site → Z) → Ω → ℝ}

/-- The average over the first letters. -/
def drop (D : Sensor Z 0 L) (O : Sensor B 0 L) (T : Z → B → ℝ) (n : ℕ) (H : (Site → Z) → Ω → ℝ)
    (w : Site → B) (σ : Ω) : ℝ :=
  ∑ x : Word Z n, (∏ i, odds D O T σ i.val (w i.val) (x i))*H (extend x) σ

omit [Nonempty Z] in
theorem odds_words (h : Under D O T) (σ : Ω) (w : Site → B) :
    ∑ x : Word Z n, ∏ i, odds D O T σ i.val (w i.val) (x i) = 1 := by
  have h₂ := prod_univ_sum (fun _ : ↥(box n) => (univ : Finset Z)) fun i z => odds D O T σ i.val (w i.val) z
  rw [Fintype.piFinset_univ] at h₂
  rw [← h₂]
  exact prod_eq_one fun i _ => odds_total h σ i.val _

theorem drop_local (h : Under D O T) (hH : Local n H) : Local n (drop D O T n H) := by
  obtain ⟨M,hM⟩ := hH.bounded
  refine ⟨fun {w w'} hw => funext fun σ => ?_,fun w => ?_,M,fun w σ => ?_⟩
  · exact sum_congr rfl fun x _ => congrArg (· * _) (prod_congr rfl fun i _ => by rw [hw _ i.property])
  · exact Finset.measurable_sum _ fun x _ =>
      (Finset.measurable_prod _ fun i _ => odds_measurable _ _ _).mul (hH.measurable _)
  · have hp (x : Word Z n) : 0 ≤ ∏ i, odds D O T σ i.val (w i.val) (x i) :=
      prod_nonneg fun i _ => odds_nonneg h ..
    calc
      _ ≤ ∑ x : Word Z n, (∏ i, odds D O T σ i.val (w i.val) (x i))*M :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
          rw [abs_mul,abs_of_nonneg (hp x)]
          exact mul_le_mul_of_nonneg_left (hM _ _) (hp x))
      _ = M := by rw [← sum_mul,odds_words h,one_mul]

theorem drop_centered (h : Under D O T) (hH : Centered L n H) : Centered L n (drop D O T n H) :=
  ⟨drop_local h hH.toLocal,fun w σ τ hs => sum_congr rfl fun x _ => by
    rw [hH.spins (extend x) hs]
    refine congrArg (· * _) (prod_congr rfl fun i _ => odds_congr (fun z hz => hs z ?_) _ _)
    exact mem_coe.mpr (Block.mem_region.mpr (by rw [Block.mem_tile.mp hz]; exact i.property))⟩

/-- The size of the box plays no role. -/
theorem drop_box (h : Under D O T) (hm : m ≤ n) (hH : Local m H) : drop D O T n H = drop D O T m H := by
  funext w σ
  rw [drop,drop,← sum_box hm (fun i => odds D O T σ i (w i)) fun i => odds_total h σ i (w i)]
  refine sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  refine congrFun (hH.letters fun i hi => ?_) σ
  simp only [extend,hi,Critical.Cut.box_subset hm hi,dite_true]

/-- Moments do not increase. -/
theorem drop_moment [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] {ν : ProbabilityMeasure Ω}
    (h : Under D O T) (hH : Local n H) (k : ℕ) :
    (∫ q, |lift (drop D O T n H) q|^k ∂joint (reader O) ν) ≤
      ∫ σ, ∑ x : Word Z n, D.weight x σ*|H (extend x) σ|^k ∂ν.toMeasure := by
  have hl := drop_local h hH
  obtain ⟨M,hM⟩ := hl.word_test
  have hT : Test (fun q : Word B n × Ω => |drop D O T n H (extend q.1) q.2|^k) (|M|^k) :=
    ⟨(measurable_norm.comp hM.1).pow_const k,fun q => by
      rw [abs_pow,abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hM.2 q).trans (le_abs_self M)) k⟩
  have h₁ := joint_words (ν := ν) O hT
  rw [show (fun q : Ω × (Site → B) => |lift (drop D O T n H) q|^k) = fun q =>
    |drop D O T n H (extend ((box n).restrict q.2)) q.1|^k from
      funext fun q => by rw [hl.eq_lift],h₁]
  obtain ⟨M',hM'⟩ := hH.bounded
  refine integral_mono_of_nonneg (.of_forall fun σ => sum_nonneg fun y _ =>
    mul_nonneg (O.weight_pos y σ).le (by positivity)) ?_ (.of_forall fun σ => ?_)
  · refine integrable_finsetSum _ fun x _ => Integrable.of_bound
      ((D.weight_test x).1.mul ((measurable_norm.comp (hH.measurable _)).pow_const k)).aestronglyMeasurable
        (|M'|^k) (.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_abs]
    exact (mul_le_of_le_one_left (by positivity) ((D.weight_test x).2 σ)).trans
      (pow_le_pow_left₀ (abs_nonneg _) ((hM' _ σ).trans (le_abs_self M')) k)
  · have hp (y : Word B n) (x : Word Z n) : 0 ≤ ∏ i, odds D O T σ i.val (extend y i.val) (x i) :=
      prod_nonneg fun i _ => odds_nonneg h ..
    calc
      _ ≤ ∑ y : Word B n, O.weight y σ*∑ x : Word Z n, (∏ i, odds D O T σ i.val (extend y i.val) (x i))*
          |H (extend x) σ|^k := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (O.weight_pos y σ).le
        have h₂ : |drop D O T n H (extend y) σ| ≤
            ∑ x : Word Z n, (∏ i, odds D O T σ i.val (extend y i.val) (x i))*|H (extend x) σ| :=
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (hp y x)])
        exact (pow_le_pow_left₀ (abs_nonneg _) h₂ k).trans
          (Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun x _ => hp y x) (odds_words h σ _)
            (fun x _ => abs_nonneg _) k)
      _ = _ := by
        simp only [mul_sum,← mul_assoc]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul]
        refine congrArg (· * _) ?_
        change ∑ y : Word B n, (∏ i, (O.read σ i.val).mass (y i))*
          (∏ i, odds D O T σ i.val (extend y i.val) (x i)) = ∏ i, (D.read σ i.val).mass (x i)
        have h₃ (y : Word B n) : (∏ i, (O.read σ i.val).mass (y i))*
            (∏ i, odds D O T σ i.val (extend y i.val) (x i)) = ∏ i, (D.read σ i.val).mass (x i)*T (x i) (y i) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun i _ => ?_
          rw [show extend y i.val = y i from congrFun (restrict_extend y) i]
          exact odds_mul ..
        have h₄ := prod_univ_sum (fun _ : ↥(box n) => (univ : Finset B)) fun i b =>
          (D.read σ i.val).mass (x i)*T (x i) b
        rw [Fintype.piFinset_univ] at h₄
        rw [sum_congr rfl fun y _ => h₃ y,← h₄]
        exact prod_congr rfl fun i _ => by rw [← mul_sum,h.total,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end

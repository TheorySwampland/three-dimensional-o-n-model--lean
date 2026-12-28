module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Move

/-! Averaging over the first unused wave prices the change of the
terminal site. The incoming weight need only be measurable and
invariant under the refreshes of this interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer

open NonGaussian Budget MeasureTheory Filter Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology Classical

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I} {c : ℝ}

open Bridge
open Relative (duration duration_pos)
open Long.Layer (fee fee_nonneg unit unit_pos toll Fast shiftCost shiftCost_pos)
open NearLeg (width width_pos)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B ℓ : ℕ} {S : Arrival}
    {ρ V M U ε : ℝ} {W : Table → ℝ≥0∞}

open Long (powers markCost markCost_nonneg)

def tested (p : Layer) (S : Arrival) (W : Table → ℝ≥0∞) (j : ℕ) :=
  ∫⁻ ω, W ω * p.test S j ω 1 ∂law

/-- The scalar clock and the length of the schedule do not involve
the choice of the initial height. -/
def baseLayer (p : Layer) : Long.Layer :=
  ⟨p.K, p.δ, p.k₀, p.k, p.J, p.old, p.s, p.anchor⟩

theorem Valid.baseLayer (h : p.Valid) : p.baseLayer.Valid := by
  obtain ⟨X, η, N, hL, _⟩ := h.schedule
  exact ⟨h.large, h.positive, h.short, h.long, h.small, h.kind, X, η, N, hL⟩

theorem measurable_counts (p : Layer) (S : Arrival) (j t : ℕ) (y : Site) (w : List S.I) :
    Measurable fun ω => p.counts S j t ω y w :=
  Finset.measurable_sum _ fun d _ => p.flag_measurable S.loc j (S.loc d) w

theorem measurable_recount (p : Layer) (S : Arrival) (j t : ℕ) :
    Measurable (p.recount S j t) :=
  Finset.measurable_sum _ fun z _ => Measurable.tsum fun w =>
    (p.measurable_counts S j t (S.loc z) w).mul_const _

theorem measurable_test_one (p : Layer) (S : Arrival) (j : ℕ) :
    Measurable fun ω => p.test S j ω 1 := by
  simp only [test_one]
  exact Finset.measurable_sum _ fun z _ => Measurable.tsum fun w =>
    (p.flag_measurable S.loc j (S.loc z) w).mul_const _

theorem weigh (S : Arrival) {f : S.I → List S.I → Table → ℝ≥0∞} (hw : Measurable W)
    (hm : ∀ d w, Measurable (f d w)) (T : Finset S.I) :
    (∫⁻ ω, W ω * (∑ d ∈ T, ∑' w, f d w ω * ordinary S.graph S.q S.a d w) ∂law) =
      total law T (ordinary S.graph S.q S.a) (fun d w ω => W ω * f d w ω) := by
  rw [total_eq_lintegral (W := fun d w ω => W ω * f d w ω) (fun d _ w => hw.mul (hm d w))]
  simp only [Finset.mul_sum,ENNReal.tsum_mul_left,mul_assoc]

theorem Valid.recount_le (hp : p.Valid)
    (ht : t < j) (hj : j ≤ p.k) (hf : p.fine j)
    (hw : Measurable W) (hu : ∀ ω c, W (p.replace (t-4) ω c) = W ω)
    (hq : p.Inner S) :
    (∫⁻ ω, W ω * p.recount S j t ω ∂law) ≤
      p.charge j t * ∫⁻ ω, W ω * p.test S (t-4) ω 1 ∂law := by
  simp only [recount,test_one]
  rw [weigh S (f := fun z v ω => p.counts S j t ω (S.loc z) v)
    hw (fun z v => p.measurable_counts S j t (S.loc z) v),
    weigh S (f := fun z v ω => p.flag S.loc (t-4) ω (S.loc z) v)
    hw (fun z v => p.flag_measurable _ _ _ v),
    ← total_const_mul (p.charge_ne_top j t)]
  refine Finset.sum_le_sum fun z _ => tsum_le_tsum fun v => mul_le_mul_left ?_ _
  rw [lintegral_const_mul' _ _ (p.charge_ne_top j t)]
  exact hp.average (loc := S.loc) (T := p.close S t (S.loc z)) (y := S.loc z) ht hj hf v
    (hq.inj.mono (fun _ hi => (in_close.mp hi).1)) (fun _ hi => (in_close.mp hi).2) hw hu

def coefficient (p : Layer) (M ρ : ℝ) (u : ℕ) := shiftCost M ρ u * angular p.K p.δ

theorem Valid.coefficient_pos (hp : p.Valid) (hM : 0 < M) (ρ : ℝ) (u : ℕ) :
    0 < p.coefficient M ρ u :=
  mul_pos (shiftCost_pos hM _ _) (angular_pos ((by norm_num : (0:ℝ) ≤ 8).trans hp.large) hp.positive)

theorem cost_eq (p : Layer) (hM : 0 < M) (ρ : ℝ) (u j t : ℕ) :
    ENNReal.ofReal (shiftCost M ρ u / p.size t^3) * p.charge j t =
      ENNReal.ofReal (p.coefficient M ρ u * (p.k:ℝ)^2 * (p.size j / p.size t)) := by
  have hs := p.size_pos t
  have hr := p.size_pos j
  have hm := shiftCost_pos hM ρ u
  rw [charge,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold coefficient
  field_simp

def payment (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ V M : ℝ)
    (u j i : ℕ) (S : Arrival) (ω : Table) :=
  toll ν ρ V p.s.v j i *
    (ENNReal.ofReal (shiftCost M ρ u / p.size (j-i)^3) * p.recount S j (j-i) ω)

theorem measurable_payment (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ V M : ℝ) (u j i : ℕ) (S : Arrival) :
    Measurable (p.payment ν ρ V M u j i S) :=
  ((p.measurable_recount S j (j-i)).const_mul _).const_mul _

theorem Ready.pay_one {i : ℕ} (h : p.Ready c B u ℓ)
    (hν : IsFreeBoundaryState betaChi ν) (hU : 0 ≤ U) (hw : p.Old W)
    (hV : 0 ≤ V) (hM : 0 < M) (hs : Fast ν ρ U ε p.k p.s.v)
    (hj : j ≤ p.k) (hi : i ∈ Finset.Ico ℓ (j+1)) (hq : p.Inner S) :
    (∫⁻ ω, W ω * p.payment ν ρ V M u j i S ω ∂law) ≤
      ENNReal.ofReal (markCost (V * U * p.coefficient M ρ u) ε p.k) *
        (ENNReal.ofReal ((2:ℝ)^(-(i:ℝ))) * p.tested S W (j-i-4)) := by
  obtain ⟨hf,ht,_⟩ := h.safe hj hi
  have hc := h.valid.recount_le ht hj hf hw.1
    (hw.2 _ ((Nat.sub_le _ _).trans_lt (ht.trans_le hj))) hq
  simp only [payment,toll,mul_left_comm (W _) (ENNReal.ofReal _) _,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (mul_le_mul_right hc _) _).trans ?_
  rw [← mul_assoc _ (p.charge ..),cost_eq p hM,← mul_assoc,
    ← ENNReal.ofReal_mul (fee_nonneg hν hV ..),← mul_assoc (ENNReal.ofReal (markCost ..)),
    ← ENNReal.ofReal_mul (markCost_nonneg (mul_nonneg (mul_nonneg hV hU)
      (h.valid.coefficient_pos hM ρ u).le) ..)]
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (hs.cost h.valid.baseLayer hj (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2) hν hM hV u)) _

theorem Ready.pay (h : p.Ready c B u ℓ)
    (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (hq : p.Inner S)
    (hV : 0 ≤ V) (hρ : 0 ≤ ρ) (hM : 0 < M) (hrate : p.Rate S ν ρ M B)
    (hU : 0 ≤ U) (hs : Fast ν ρ U ε p.k p.s.v) (hw : p.Old W) (hj : j ≤ p.k) (hl : ℓ ≤ j) :
    p.tested S W j ≤ p.escaped S ν V c j ℓ W +
      ENNReal.ofReal (markCost (V * U * p.coefficient M ρ u) ε p.k) *
        powers (p.tested S W) 4 ℓ j := by
  have hm (i) : Measurable fun ω => W ω * p.payment ν ρ V M u j i S ω := hw.1.mul (p.measurable_payment ν ρ V M u j i S)
  refine le_trans (lintegral_mono (g := fun ω => W ω * p.survival S ν V c j ℓ ω +
    ∑ i ∈ Finset.Ico ℓ (j+1), W ω * p.payment ν ρ V M u j i S ω)
    (μ := law) fun ω => ?_) ?_
  · dsimp only
    rw [← Finset.mul_sum,← mul_add]
    exact mul_le_mul_right (h.pointwise hν hB hq hV hρ hM hrate hj hl ω) _
  have hadd : Measurable fun ω => ∑ i ∈ Finset.Ico ℓ (j+1), W ω * p.payment ν ρ V M u j i S ω :=
    Finset.measurable_sum _ fun i _ => hm i
  rw [lintegral_add_right _ hadd,
    lintegral_finsetSum _ (f := fun i ω => W ω * p.payment ν ρ V M u j i S ω) (fun i _ => hm i),powers,Finset.mul_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ hi => h.pay_one hν hU hw hV hM hs hj hi hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer
end

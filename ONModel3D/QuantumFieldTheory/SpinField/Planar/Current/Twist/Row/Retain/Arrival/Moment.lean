module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Survive.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Result

/-! Products of fixed windows yield the moments centred at the
true endpoint. Every approximation window used here lies inside
the intact panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Long.Cone.State (plateau smear chain)
open Long.Cone.Flow (ordered)
open Long.Cone.Close (unitTime unitTime_pos centred Cells Dress bound exists_cells replicate_sum edge)
open Threshold

section
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v n : ℕ}
  {f g w N φ ψ : Space → ℝ} {T : Finset Space} {χ : Space → Space → ℝ} {κ : ℝ}
  {b y : S.I} {r : S.I → ℝ}

/-- The clock of one fixed window. -/
def fixedClock (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (φ : Space → ℝ)
    (r : S.I → ℝ) : ℝ :=
  (∑ y, φ (place v S.o (S.loc y)) * (S.q y - r y)) / unitTime ν v

theorem clocks_replicate (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (φ : Space → ℝ) (j : ℕ) (r : S.I → ℝ) :
    clocks S ν v (List.replicate j φ) r = fixedClock S ν v φ r ^ j := by
  rw [clocks,List.map_replicate,List.prod_replicate]
  rfl

theorem Ready.near (h : S.Ready M v) (hM : 16 ≤ M) (hy : ‖place v S.o (S.loc y)‖ ≤ 7) : S.q y = 1 :=
  h.clean hM _ (place_panel (by norm_num : (7:ℝ) < 16) hy)

theorem Ready.window (h : S.Ready M v) (hM : 16 ≤ M) (hφ : Window φ 7) (y : S.I) :
    φ (place v S.o (S.loc y)) * (S.q y - r y) = φ (place v S.o (S.loc y)) * (1 - r y) := by
  by_cases hy : ‖place v S.o (S.loc y)‖ ≤ 7
  · rw [Ready.near h hM hy]
  · rw [hφ.outside _ (not_le.mp hy),zero_mul,zero_mul]

theorem Ready.load_nonneg (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    (hφ : Window φ 7) (hr : r ≤ 1) : 0 ≤ fixedClock S ν v φ r := by
  refine div_nonneg (Finset.sum_nonneg fun y _ => ?_) (unitTime_pos hν v).le
  rw [Ready.window h hM hφ]
  exact mul_nonneg (hφ.nonneg _) (sub_nonneg.mpr (hr y))

theorem Ready.load_mono (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    (hφ : Window φ 7) (hψ : Window ψ 7) (hr : r ≤ 1) (hl : ∀ x, φ x ≤ ψ x) :
    fixedClock S ν v φ r ≤ fixedClock S ν v ψ r := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (unitTime_pos hν v).le
  rw [Ready.window h hM hφ,Ready.window h hM hψ]
  exact mul_le_mul_of_nonneg_right (hl _) (sub_nonneg.mpr (hr y))

theorem Ready.load_close (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    (hφ : Window φ 7) (hψ : Window ψ 7) (hN : Window N 7) (hr : r ≤ 1)
    (hl : ∀ x, |φ x - ψ x| ≤ κ * N x) :
    |fixedClock S ν v φ r - fixedClock S ν v ψ r| ≤ κ * fixedClock S ν v N r := by
  have hp := unitTime_pos hν v
  rw [fixedClock,fixedClock,fixedClock,← sub_div,abs_div,abs_of_pos hp,← mul_div_assoc,← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hp.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hy : 0 ≤ 1 - r y := sub_nonneg.mpr (hr y)
  rw [Ready.window h hM hφ,Ready.window h hM hψ,Ready.window h hM hN,← sub_mul,abs_mul,
    abs_of_nonneg hy,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl _) hy

/-- The centred clock at the terminal vertex. -/
theorem Ready.load_centred (h : S.Ready M v) (hM : 16 ≤ M)
    (hc : Window (centred g w (place v S.o (S.loc b))) 7) :
    fixedClock S ν v (centred g w (place v S.o (S.loc b))) r = g (place v S.o (S.loc b)) * S.clock ν v w b r := by
  rw [fixedClock,Arrival.clock,← mul_div_assoc,Finset.mul_sum]
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ => ?_)
  rw [Ready.window h hM hc,centred,mul_assoc]
  congr 3
  rw [place,place,place,← smul_sub,sub_sub_sub_cancel_right]

theorem cell_at (hc : Cells f w g N n κ T χ) (hw : Window w 2) (h : S.Ready M v)
    (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) (hκ : 0 ≤ κ) (hr : r ≤ 1)
    (b : S.I) :
    |∑ c ∈ T, χ c (place v S.o (S.loc b)) * fixedClock S ν v (centred g w c) r ^ (n+1) -
      f (place v S.o (S.loc b)) * S.clock ν v w b r ^ (n+1)| ≤
        κ * (n+1) * (plateau 6 (place v S.o (S.loc b)) * fixedClock S ν v N r ^ (n+1)) := by
  let β := place v S.o (S.loc b)
  let X := fixedClock S ν v N r
  let A := fixedClock S ν v (centred g w β) r
  have hβ := hc.centre hw.continuous β
  have hX : 0 ≤ X := Ready.load_nonneg h hν hM hc.major hr
  have hA : f β * S.clock ν v w b r ^ (n+1) = A^(n+1) := by
    rw [← (hc.root β).2,← mul_pow]
    exact congrArg (·^(n+1)) (Ready.load_centred h hM hβ).symm
  have hs : A^(n+1) = ∑ c ∈ T, χ c β * A^(n+1) := by
    rw [← Finset.sum_mul]
    by_cases hz : g β = 0
    · have h₀ : A = 0 := by
        rw [show A = g β * S.clock ν v w b r from Ready.load_centred h hM hβ,hz,zero_mul]
      rw [h₀,zero_pow n.succ_ne_zero,mul_zero]
    · rw [hc.sum β hz,one_mul]
  change |∑ c ∈ T, χ c β * fixedClock S ν v (centred g w c) r ^ (n+1) - f β * _| ≤
    κ * (n+1) * (plateau 6 β * X^(n+1))
  rw [hA,hs,← Finset.sum_sub_distrib]
  have ht (c : Space) (hT : c ∈ T) :
      |χ c β * fixedClock S ν v (centred g w c) r ^ (n+1) - χ c β * A^(n+1)| ≤
        χ c β * (κ * (n+1) * X^(n+1)) := by
    have hp := (hc.part c hT).nonneg β
    rw [← mul_sub,abs_mul,abs_of_nonneg hp]
    by_cases hz : χ c β = 0
    · rw [hz,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hp
    have hcw := hc.mark c hT
    have hd : |fixedClock S ν v (centred g w c) r - A| ≤ κ * X := Ready.load_close h hν hM hcw hβ hc.major hr
      fun x => by rw [abs_sub_comm]; exact hc.close c hT β hz x
    have h₁ := Ready.load_nonneg h hν hM hcw hr
    have h₂ := Ready.load_nonneg h hν hM hβ hr
    have h₃ := Ready.load_mono h hν hM hcw hc.major hr fun x => (hc.below c x).2
    have h₄ := Ready.load_mono h hν hM hβ hc.major hr fun x => (hc.below β x).2
    have hm : max |fixedClock S ν v (centred g w c) r| |A| ≤ X :=
      max_le (by rwa [abs_of_nonneg h₁]) (by rwa [abs_of_nonneg h₂])
    refine (abs_pow_sub_pow_le _ _ _).trans ?_
    rw [Nat.add_sub_cancel]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
      (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hm n) (by positivity)
      (mul_nonneg ((abs_nonneg _).trans hd) (Nat.cast_nonneg _))).trans_eq ?_
    push_cast
    ring
  have hk : 0 ≤ κ * (n+1) * X^(n+1) := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (hc.total β) hk).trans_eq (by ring)

theorem Ready.load_integrable (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    (hφ : Window φ 7) (j : ℕ) (b : S.I) :
    Integrable (fun t : History S.I => fixedClock S ν v φ (t 0) ^ j)
      (Marked.law S.graph S.q S.a b) := by
  have hf := Marked.law_finite S.graph S.a b h.nonneg
  have hm : Measurable fun t : History S.I => fixedClock S ν v φ (t 0) := by
    unfold fixedClock
    fun_prop
  refine Integrable.of_bound (hm.pow_const j).aestronglyMeasurable (fixedClock S ν v φ 0 ^ j)
    ((h.bound b).mono fun t ht => ?_)
  have h₀ := Ready.load_nonneg h hν hM hφ ht.2
  rw [Real.norm_of_nonneg (pow_nonneg h₀ j)]
  refine pow_le_pow_left₀ h₀ (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (hφ.nonneg _)) (unitTime_pos hν v).le) j
  exact sub_le_sub_left (ht.1 y) _

/-- The comparison of the normalized readings. -/
theorem cell_moment (hc : Cells f w g N n κ T χ) (hw : Window w 2) (h : S.Ready M v)
    (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) (hκ : 0 ≤ κ) :
    |∑ c ∈ T, reading S ν v (List.replicate (n+1) (centred g w c)) (χ c) -
      S.moment ν v f w (n+1)| ≤
        κ * (n+1) * reading S ν v (List.replicate (n+1) N) (plateau 6) := by
  have hp := h.row_pos
  let L (b : S.I) := Marked.law S.graph S.q S.a b
  have hi (c : Space) (hT : c ∈ T) (b : S.I) := Ready.load_integrable h hν hM (hc.mark c hT) (n+1) b
  have hj (b : S.I) := Ready.load_integrable h hν hM hc.major (n+1) b
  have hk (b : S.I) := h.integrable_clock hν hw.nonneg (continuous_pow (n+1)) b
  let D (b : S.I) (t : History S.I) : ℝ :=
    ∑ c ∈ T, χ c (place v S.o (S.loc b)) * fixedClock S ν v (centred g w c) (t 0) ^ (n+1) -
      f (place v S.o (S.loc b)) * S.clock ν v w b (t 0) ^ (n+1)
  have hs (b : S.I) : Integrable (fun t : History S.I => ∑ c ∈ T,
      χ c (place v S.o (S.loc b)) * fixedClock S ν v (centred g w c) (t 0) ^ (n+1)) (L b) :=
    integrable_finsetSum _ fun c hT => (hi c hT b).const_mul _
  have hD (b : S.I) : (∫ t, D b t ∂L b) =
      (∑ c ∈ T, χ c (place v S.o (S.loc b)) * ∫ t, fixedClock S ν v (centred g w c) (t 0) ^ (n+1) ∂L b) -
        f (place v S.o (S.loc b)) * ∫ t, S.clock ν v w b (t 0) ^ (n+1) ∂L b := by
    rw [integral_sub (hs b) ((hk b).const_mul _),integral_const_mul,
      integral_finsetSum _ fun c hT => (hi c hT b).const_mul _]
    simp_rw [integral_const_mul]
    rfl
  have he : ∑ c ∈ T, reading S ν v (List.replicate (n+1) (centred g w c)) (χ c) -
      S.moment ν v f w (n+1) = (∑ b, ∫ t, D b t ∂L b) / S.row v := by
    simp only [reading,clocks_replicate,Arrival.moment]
    rw [← Finset.sum_div,Finset.sum_comm,← sub_div,← Finset.sum_sub_distrib]
    exact congrArg (· / _) (Finset.sum_congr rfl fun b _ => (hD b).symm)
  rw [he,abs_div,abs_of_pos hp]
  simp only [reading,clocks_replicate]
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun b _ => ?_)) hp.le
  rw [← integral_const_mul,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
  · exact ((hs b).sub ((hk b).const_mul _)).abs
  · exact ((hj b).const_mul _).const_mul _
  · filter_upwards [h.bound b] with t ht
    exact cell_at hc hw h hν hM hκ ht.2 b

end

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ → ℕ} {𝒰 : Filter ℕ}
  {S : ℕ → Arrival} {U f w φ : Space → ℝ} {K : Space → ℝ≥0∞} {h : Measure Space} {M n : ℕ}

/-- The joint readings of windows in the inner ball, with one measure for the first mark. -/
def Carries (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (𝒰 : Filter ℕ)
    (S : ℕ → Arrival) (U : Space → ℝ) (h : Measure Space) : Prop :=
  IsFiniteMeasure h ∧ ∀ (l : List (Space → ℝ)) (f : Space → ℝ), l ≠ [] →
    (∀ φ ∈ l, Window φ 7) → Window f 7 →
      Tendsto (fun i => reading (S i) ν (v i) l f) 𝒰
        (𝓝 (l.permutations.map fun m => ordered U h m f).sum)

/-- Only the part of the first measure in the inner ball is read by inner windows. -/
theorem carries_of_ball {k : Measure Space} [IsFiniteMeasure h] (hc : Carried ν v 𝒰 S U k)
    (he : k.restrict (Metric.ball 0 7) = h.restrict (Metric.ball 0 7)) : Carries ν v 𝒰 S U h := by
  refine ⟨inferInstance,fun l f hl hw hf => ?_⟩
  have ht := hc.2 l f hl (fun φ hφ => (hw φ hφ).mono (by norm_num)) (hf.mono (by norm_num))
  have hs : (l.permutations.map fun m => ordered U k m f) =
      l.permutations.map fun m => ordered U h m f := by
    refine List.map_congr_left fun m hm => ?_
    have hp := List.mem_permutations.mp hm
    cases m with
    | nil => exact (hl hp.symm.eq_nil).elim
    | cons φ m =>
      have hφ := hw φ (hp.subset List.mem_cons_self)
      have hz (μ : Measure Space) : (∫ x, φ x * Flow.tail U m f x ∂μ) =
          ∫ x in Metric.ball 0 7, φ x * Flow.tail U m f x ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [edge hφ hx,zero_mul]).symm
      rw [ordered,ordered,hz k,hz h,he]
  rwa [hs] at ht

theorem Carries.equal (hc : Carries ν v 𝒰 S U h) (hφ : Window φ 7) (hf : Window f 7) (n : ℕ) :
    Tendsto (fun i => reading (S i) ν (v i) (List.replicate (n+1) φ) f) 𝒰
      (𝓝 (((n+1).factorial:ℝ) * ordered U h (List.replicate (n+1) φ) f)) := by
  have ht := hc.2 (List.replicate (n+1) φ) f (by simp)
    (fun ψ hψ => by rwa [List.eq_of_mem_replicate hψ]) hf
  rwa [replicate_sum] at ht

/-- The conclusion for single states with the same measure at the first mark and at the end. -/
theorem moments (hU : Dress U K) (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i)) (he : Ended ν v 𝒰 S h) (hc : Carries ν v 𝒰 S U h)
    (hf : Window f 5) (hw : Window w 2) (j : ℕ) :
    Tendsto (fun i => (S i).moment ν (v i) f w j) 𝒰 (𝓝 (chain U w (smear f h) j)) := by
  have hh := hc.1
  have hf' : Window f 7 := hf.mono (by norm_num)
  cases j with
  | zero =>
    have h₀ : chain U w (smear f h) 0 = ∫ x, f x ∂h := by simp [chain,smear]
    rw [h₀]
    refine (he.2 f (hf'.mono (by norm_num))).congr fun i => ?_
    simp only [reading,clocks,List.map_nil,List.prod_nil,Arrival.moment,pow_zero]
  | succ n =>
    obtain ⟨g,hg,hcell⟩ := exists_cells hf hw n
    have hP : Window (plateau 6) 7 := (State.plateau_window 6).mono (by norm_num)
    obtain ⟨_,_,h₁⟩ := hcell 1 one_pos
    have hN := h₁.major
    let B := ordered U h (List.replicate (n+1) (bound g w)) (plateau 6)
    let Q := ((n+1).factorial:ℝ) * B
    have hB : 0 ≤ B := hU.ordered_nonneg hN hP n
    have hQ : 0 ≤ Q := by positivity
    let C := (n+1) * (Q+1) + ((n+1).factorial:ℝ) * (3^(n+1) * B)
    have hC : 0 ≤ C := by positivity
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let κ := min 1 (ε/(2*(C+1)))
    have hκ : 0 < κ := lt_min one_pos (by positivity)
    have hκC : κ * C < ε/2 := by
      have hk : κ * C ≤ ε/(2*(C+1)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC
      refine hk.trans_lt ?_
      rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    obtain ⟨T,χ,hcut⟩ := hcell κ hκ
    have ht := tendsto_finsetSum T fun c hT =>
      Carries.equal hc (hcut.mark c hT) (hcut.part c hT) n
    have hr := Carries.equal hc hN hP n
    filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε),
      hr.eventually_lt_const (show ((n+1).factorial:ℝ) * B < Q+1 from lt_add_one _)] with i hi₁ hi₂
    have hm := cell_moment hcut hw (hS i) hν hM hκ.le
    have hl := hcut.compare (h := h) hU hg hf hw hκ.le (min_le_left _ _)
    rw [Real.dist_eq,← Finset.mul_sum] at hi₁
    rw [Real.dist_eq,chain]
    have hq : κ * (n+1) * reading (S i) ν (v i) (List.replicate (n+1) (bound g w)) (plateau 6) ≤
        κ * ((n+1) * (Q+1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi₂.le (by positivity)) hκ.le
    have hl' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (n+1).factorial)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n+1).factorial),← abs_mul,mul_sub,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n+1).factorial)] at hl'
    have hκC' : κ * ((n+1) * (Q+1)) + ((n+1).factorial:ℝ) * (κ * 3^(n+1) * B) = κ * C := by
      simp only [C]; ring
    rw [abs_lt] at hi₁ ⊢
    rw [abs_le] at hm hl'
    constructor <;> linarith [hm.1,hm.2,hl'.1,hl'.2,hi₁.1,hi₁.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end

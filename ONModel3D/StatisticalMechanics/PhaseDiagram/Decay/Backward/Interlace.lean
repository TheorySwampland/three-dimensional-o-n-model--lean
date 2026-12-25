module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Head
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State

/-! The interlacing at one site for a boundary state, positive/orbit.md (1) and
reconnect/relation.md (2): the rate of a single end and the mass of a double end are paid
by the mean times of the first arm, relative to the double mark at the same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open MeasureTheory Filter
open scoped Topology
open Product
open Decay.Graph (mass)
open Duration (Window windowed unit push push_nonneg push_unit row arm visit stay spread tendsto_table
  windowed_nonneg unit_nonneg)
open Duration.Cut (excess)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Threshold (BoundaryState)

section Finite

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {N : ℕ+} {i j m : Fin N}
  {u v : E → I} {J : E → ℝ} {P : Multiset (I → ℝ)} {W p : I → ℝ} {x : I} {k : ℕ}
  (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W)
  (hP : ∀ f ∈ P, 0 ≤ f) (hk : P.card = k + 2)
  (hQ : 0 < mass u v J i j W (spot x ::ₘ spot x ::ₘ P))
include hij hi hj hJ hW hP hk hQ

/-- The quadratic polynomial has no zero in the upper half plane. -/
theorem quad_stable {t : ℂ} (ht : 0 < t.im) :
    Polynomial.aeval t (quadOf u v J i j m P W x k) ≠ 0 := by
  have : Nonempty I := ⟨x⟩
  induction P using Quotient.inductionOn with | _ L
  have hZ : ((LeeYang.partition (LayerBridge.Capacity.exchange (N := N) u v J) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos
      (LayerBridge.Capacity.continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  have hx := ray_causal (N := N) hi.symm (spot_nonneg x) (s := 1) (by simp)
  refine (stable_of_source hJ hij hW (l := ray i m 1 (spot x) :: ray i m 1 (spot x) :: rays i j L [])
    (w := ray i j 1 0) (fun a ha => ?_) (ray_causal hij le_rfl (by simp))
    (mul_ne_zero hZ (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (by norm_num)))
    (source_two hij hi hj L 0 hk)).2 (quad_ne_zero hQ) t ht
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hx
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hx
  exact rays_causal hij hP (by simp) a ha

/-- One end at `x`, positive/orbit.md (1). -/
theorem near_le : near u v J i j P W x * mass u v J i j W (spot x ::ₘ spot x ::ₘ P) ≤
    4 * time u v J i j m P W x * mass u v J i j W (spot x ::ₘ P) := by
  have : Nonempty I := ⟨x⟩
  have hx := ray_causal (N := N) hi.symm (spot_nonneg x) (s := 1) (by simp)
  have hT := (quad_sign hQ fun t ht => quad_stable hij hi hj hJ hW hP hk hQ ht).1
  have hL : 0 < mass u v J i j W (spot x ::ₘ P) := Graph.Row.mass_pos hij hJ hW (spot_nonneg x)
    (Multiset.forall_mem_cons.mpr ⟨spot_nonneg x, hP⟩) hQ
  have hV : 0 ≤ near u v J i j P W x := div_nonneg (table_nonneg hij hJ hP
    (Multiset.forall_mem_cons.mpr ⟨spot_nonneg x, fun f hf => Multiset.eq_of_mem_replicate hf ▸ hW⟩))
      (Nat.cast_nonneg _)
  have hU : 0 ≤ both u v J i j P W x := div_nonneg (table_nonneg hij hJ hP
    (Multiset.forall_mem_cons.mpr ⟨spot_nonneg x, Multiset.forall_mem_cons.mpr ⟨spot_nonneg x,
      fun f hf => Multiset.eq_of_mem_replicate hf ▸ hW⟩⟩)) (Nat.cast_nonneg _)
  refine line_quad (k := k) ?_ hV hL hU hT
  induction P using Quotient.inductionOn with | _ L
  have hZ : ((LeeYang.partition (LayerBridge.Capacity.exchange (N := N) u v J) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos
      (LayerBridge.Capacity.continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  refine (stable_of_source hJ hij hW (l := ray i m 1 (spot x) :: rays i j L [])
    (w := ray i m 1 (spot x)) (fun a ha => ?_) hx
    (mul_ne_zero hZ (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (by norm_num)))
    (source_one hij hi hj L hk)).1 (quad_ne_zero hQ)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hx
  exact rays_causal hij hP (by simp) a ha

/-- Two ends at `x`, reconnect/relation.md (2). -/
theorem both_le (hp : 0 ≤ p) (hQ' : 0 < mass u v J i j W (spot x ::ₘ spot x ::ₘ p ::ₘ P)) :
    both u v J i j (p ::ₘ P) W x * mass u v J i j W (spot x ::ₘ spot x ::ₘ P) ≤
      16 * time u v J i j m (p ::ₘ P) W x * time u v J i j m P W x := by
  have : Nonempty I := ⟨x⟩
  have hx := ray_causal (N := N) hi.symm (spot_nonneg x) (s := 1) (by simp)
  have hP' : ∀ f ∈ p ::ₘ P, 0 ≤ f := Multiset.forall_mem_cons.mpr ⟨hp, hP⟩
  have hT' := (quad_sign hQ' fun t ht => quad_stable (k := k + 1) hij hi hj hJ hW hP'
    (by rw [Multiset.card_cons, hk]) hQ' ht).1
  have hU : 0 ≤ both u v J i j P W x := div_nonneg (table_nonneg hij hJ hP
    (Multiset.forall_mem_cons.mpr ⟨spot_nonneg x, Multiset.forall_mem_cons.mpr ⟨spot_nonneg x,
      fun f hf => Multiset.eq_of_mem_replicate hf ▸ hW⟩⟩)) (Nat.cast_nonneg _)
  refine quad_quad (k := k) ?_ (fun t ht => quad_stable hij hi hj hJ hW hP hk hQ ht) hQ hU hT'
    hQ'.le
  induction P using Quotient.inductionOn with | _ L
  have hZ : ((LeeYang.partition (LayerBridge.Capacity.exchange (N := N) u v J) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos
      (LayerBridge.Capacity.continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  refine (stable_of_source hJ hij hW (l := ray i m 1 (spot x) :: ray i m 1 (spot x) :: rays i j L [])
    (w := ray i j 1 p) (fun a ha => ?_) (ray_causal hij hp (by simp))
    (mul_ne_zero hZ (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (by norm_num)))
    (source_two hij hi hj L p hk)).1 (neg_ne_zero.mpr (quad_ne_zero hQ'))
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hx
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hx
  exact rays_causal hij hP (by simp) a ha

end Finite

variable {N : ℕ+} {i j m : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : Window} {k : ℕ} {x : Site}

/-- The mass of `k` arms with one further label at `x`. -/
def once (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ)
    (x : Site) : ℝ :=
  Decay.Graph.State.mass i j ν W (unit x ::ₘ Multiset.replicate k (unit 0))

/-- The mass of `k` arms with two further labels at `x`. -/
def twice (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ)
    (x : Site) : ℝ :=
  Decay.Graph.State.mass i j ν W (unit x ::ₘ unit x ::ₘ Multiset.replicate k (unit 0))

theorem spare_torus {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (β : ℝ) (p : Site →+ T)
    (W : Window) (k : ℕ) (x : Site) :
    excess i j m (torusState N β p) W k x = spare Prod.fst (torusTarget p) (fun _ => β) i j m
      (Multiset.replicate k (spot 0)) (Multiset.replicate k (push p W)) (p x) := by
  have hl (η : PeriodicConfig N T) : labels i j (Multiset.replicate k (spot 0))
      (Multiset.replicate k (push p W)) η = spread i j (Multiset.replicate k (unit 0))
        (Multiset.replicate k W) (extendPeriod p η) := by
    rw [← Duration.labels_push, Multiset.map_replicate, Multiset.map_replicate, push_unit, map_zero]
  rw [excess, torusState, integral_periodLaw p _ (Duration.Cut.continuous_excess i j m W k x),
    integral_torusLaw, spare]
  simp only [LeeYang.mean, LeeYang.partition, LayerBridge.Capacity.exchange_eq_torus, hl]
  rfl

section Limit

open Decay.Graph.State (image mass_limit)

variable (h : BoundaryState β ν)
include h

theorem time_limit (k : ℕ) (W : Window) (x : Site) :
    Tendsto (fun n => time Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j m
      (Multiset.replicate k (spot 0)) (image n W) (dyadicProjection n x)) atTop
        (𝓝 (excess i j m ν W k x / k.factorial)) := by
  have ht := (Duration.tendsto_observe h (Duration.Cut.continuous_excess i j m W k x)).div_const
    (k.factorial : ℝ)
  simp only [time, Multiset.card_replicate, ← spare_torus]
  exact ht

theorem near_limit (k : ℕ) (W : Window) (x : Site) :
    Tendsto (fun n => near Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (Multiset.replicate k (spot 0)) (image n W) (dyadicProjection n x)) atTop
        (𝓝 (row i j ν W (unit x) k 1 / (k - 1).factorial)) := by
  have ht := (tendsto_table (i := i) (j := j) h (Multiset.replicate k (unit 0))
    (unit x ::ₘ Multiset.replicate (k - 1) W)).div_const ((k - 1).factorial : ℝ)
  simp only [Multiset.map_replicate, Multiset.map_cons, push_unit, map_zero] at ht
  simpa only [near, row, Multiset.card_replicate, Multiset.replicate_one,
    Multiset.singleton_add] using ht

theorem both_limit (k : ℕ) (W : Window) (x : Site) :
    Tendsto (fun n => both Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (Multiset.replicate k (spot 0)) (image n W) (dyadicProjection n x)) atTop
        (𝓝 (row i j ν W (unit x) k 2 / (k - 2).factorial)) := by
  have ht := (tendsto_table (i := i) (j := j) h (Multiset.replicate k (unit 0))
    (unit x ::ₘ unit x ::ₘ Multiset.replicate (k - 2) W)).div_const ((k - 2).factorial : ℝ)
  simp only [Multiset.map_replicate, Multiset.map_cons, push_unit, map_zero] at ht
  have he : Multiset.replicate 2 (unit x) + Multiset.replicate (k - 2) W =
      unit x ::ₘ unit x ::ₘ Multiset.replicate (k - 2) W := by simp [Multiset.replicate_succ]
  simpa only [both, row, Multiset.card_replicate, he] using ht

theorem once_limit (k : ℕ) (W : Window) (x : Site) :
    Tendsto (fun n => mass Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (image n W) (spot (dyadicProjection n x) ::ₘ Multiset.replicate k (spot 0))) atTop
        (𝓝 (once i j ν W k x)) := by
  have ht := mass_limit (i := i) (j := j) h W (unit x ::ₘ Multiset.replicate k (unit 0))
  simp only [Multiset.map_replicate, Multiset.map_cons, image, push_unit, map_zero] at ht
  exact ht

theorem twice_limit (k : ℕ) (W : Window) (x : Site) :
    Tendsto (fun n => mass Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (image n W) (spot (dyadicProjection n x) ::ₘ spot (dyadicProjection n x) ::ₘ
        Multiset.replicate k (spot 0))) atTop (𝓝 (twice i j ν W k x)) := by
  have ht := mass_limit (i := i) (j := j) h W (unit x ::ₘ unit x ::ₘ Multiset.replicate k (unit 0))
  simp only [Multiset.map_replicate, Multiset.map_cons, image, push_unit, map_zero] at ht
  exact ht

variable (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (hW : 0 ≤ W)
include hij hi hj hW

/-- The rate of one end at `x` against the mean time, positive/orbit.md (1). -/
theorem visit_le (hk : 2 ≤ k) (hA : 0 < arm i j ν W k) (hQ : 0 < twice i j ν W k x) :
    visit i j ν W k x * twice i j ν W k x ≤ 2 * stay i j m ν W k x * once i j ν W k x := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hl := le_of_tendsto_of_tendsto ((near_limit (i := i) (j := j) h (l + 2) W x).mul
    (twice_limit h (l + 2) W x)) (((time_limit (i := i) (j := j) (m := m) h (l + 2) W x).const_mul
      4).mul (once_limit h (l + 2) W x)) (by
    filter_upwards [(twice_limit (i := i) (j := j) h (l + 2) W x).eventually (lt_mem_nhds hQ)]
      with n hn
    exact near_le hij hi hj (fun _ => h.pos.le) (push_nonneg _ hW)
      (fun f hf => Multiset.eq_of_mem_replicate hf ▸ spot_nonneg 0) (Multiset.card_replicate _ _) hn)
  have hf : ((l + 2).factorial : ℝ) = (l + 2) * (l + 1).factorial := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h1 : (0 : ℝ) < (l + 1).factorial := by exact_mod_cast (l + 1).factorial_pos
  have hM : 0 < Duration.Cut.mass i j ν W (l + 2) := by
    rw [Duration.Cut.arm_eq] at hA
    exact (div_pos_iff_of_pos_right (by positivity)).mp hA
  have hv : visit i j ν W (l + 2) x = row i j ν W (unit x) (l + 2) 1 / (l + 1).factorial *
      ((l + 1).factorial / Duration.Cut.mass i j ν W (l + 2)) := by
    rw [visit, Duration.Cut.arm_eq, mul_div_cancel₀ _ (by positivity)]
    field_simp
  have ht : 2 * stay i j m ν W (l + 2) x = 4 * (excess i j m ν W (l + 2) x / (l + 2).factorial) *
      ((l + 1).factorial / Duration.Cut.mass i j ν W (l + 2)) := by
    rw [Duration.Cut.stay_eq, hf]
    push_cast
    field_simp
    ring
  rw [hv, ht, mul_right_comm, mul_right_comm _ _ (once i j ν W (l + 2) x)]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

/-- The mean time is nonnegative at a site with a positive double mark. -/
theorem stay_nonneg (hk : 2 ≤ k) (hQ : 0 < twice i j ν W k x) : 0 ≤ stay i j m ν W k x := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have ht : 0 ≤ excess i j m ν W (l + 2) x / (l + 2).factorial := by
    refine ge_of_tendsto (time_limit (i := i) (j := j) (m := m) h (l + 2) W x) ?_
    filter_upwards [(twice_limit (i := i) (j := j) h (l + 2) W x).eventually (lt_mem_nhds hQ)]
      with n hn
    exact (quad_sign hn fun t ht => quad_stable hij hi hj (fun _ => h.pos.le) (push_nonneg _ hW)
      (fun f hf => Multiset.eq_of_mem_replicate hf ▸ spot_nonneg 0) (Multiset.card_replicate _ _) hn
        ht).1
  have hf : (0 : ℝ) < (l + 2).factorial := by exact_mod_cast (l + 2).factorial_pos
  have he : 0 ≤ excess i j m ν W (l + 2) x := by
    have := mul_nonneg ht hf.le
    rwa [div_mul_cancel₀ _ hf.ne'] at this
  have hM : 0 ≤ Duration.Cut.mass i j ν W (l + 2) := windowed_nonneg h hij
    (fun v hv => Multiset.eq_of_mem_replicate hv ▸ unit_nonneg 0)
    fun v hv => Multiset.eq_of_mem_replicate hv ▸ hW
  rw [Duration.Cut.stay_eq]
  positivity

/-- The mass of two ends at `x` against two mean times, reconnect/relation.md (2). -/
theorem row_two_le (hk : 2 ≤ k) (hA : 0 < arm i j ν W k) (hA' : 0 < arm i j ν W (k + 1))
    (hQ : 0 < twice i j ν W k x) (hQ' : 0 < twice i j ν W (k + 1) x) :
    row i j ν W (unit x) (k + 1) 2 / (k - 1).factorial * twice i j ν W k x ≤
      4 * (k + 1) * k * (arm i j ν W (k + 1) * stay i j m ν W (k + 1) x) *
        (arm i j ν W k * stay i j m ν W k x) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hl := le_of_tendsto_of_tendsto ((both_limit (i := i) (j := j) h (l + 2 + 1) W x).mul
    (twice_limit (i := i) (j := j) h (l + 2) W x)) (((time_limit (i := i) (j := j) (m := m) h
      (l + 2 + 1) W x).const_mul 16).mul (time_limit (i := i) (j := j) (m := m) h (l + 2) W x)) (by
    filter_upwards [(twice_limit (i := i) (j := j) h (l + 2) W x).eventually (lt_mem_nhds hQ),
      (twice_limit (i := i) (j := j) h (l + 2 + 1) W x).eventually (lt_mem_nhds hQ')] with n hn hn'
    rw [Multiset.replicate_succ (spot 0) (l + 2)] at hn' ⊢
    exact both_le hij hi hj (fun _ => h.pos.le) (push_nonneg _ hW)
      (fun f hf => Multiset.eq_of_mem_replicate hf ▸ spot_nonneg 0) (Multiset.card_replicate _ _) hn
        (spot_nonneg 0) hn')
  have hs (k : ℕ) (hk : 0 < k) (hA : 0 < arm i j ν W k) :
      arm i j ν W k * stay i j m ν W k x = 2 / k * (excess i j m ν W k x / k.factorial) := by
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Duration.Cut.arm_eq] at hA ⊢
    have hM := (div_pos_iff_of_pos_right hf).mp hA
    rw [Duration.Cut.stay_eq]
    field_simp
  rw [hs _ (by omega) hA, hs _ (by omega) hA']
  refine hl.trans_eq ?_
  push_cast
  field_simp
  ring

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end

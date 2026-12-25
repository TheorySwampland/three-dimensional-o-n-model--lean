module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle

/-! Fixed labels with one optional label of the same colour at every site,
nullcone/diagram.md (3). The colour vectors are causal, in particular `e i + I f` with a
real vector `f` orthogonal to `e i`. The polynomial of the optional labels has no zero in
the open right half plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Metric
open scoped Topology
open StatisticalMechanics.LeeYang
open LayerBridge.Capacity (exchange continuous_exchange)
open Graph.Source (average average_sum reading reading_causal uniform_zero)

variable {I E ι : Type} [Fintype I] [Fintype E] [Fintype ι] {N : ℕ+} {i : Fin N} {u v : E → I}
  {J : E → ℝ} {f : Fin N → ℝ} {y : I} {s t : ℂ}

/-- The complex vector `e i + I f`. The entry of `f` at `i` is not used. -/
def null (i : Fin N) (f : Fin N → ℝ) (a : Fin N) : ℂ := if a = i then 1 else Complex.I * f a

/-- The label with the colour vector `w` at the site `y`. -/
def look (w : Fin N → ℂ) (y : I) (σ : I → Spin N) : ℂ := ∑ a, w a * ((σ y).val a : ℂ)

omit [Fintype I] in
theorem continuous_look (w : Fin N → ℂ) (y : I) : Continuous (look (N := N) w y) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply y))))

/-- The direction of the source of a label. -/
def toward [DecidableEq I] (i : Fin N) (f : Fin N → ℝ) (y : I) : Axis I N → ℝ
  | none => 0
  | some (x, k) => if x = y then (if k = i then 1 else f k) else 0

omit [Fintype I] in
theorem toward_causal [DecidableEq I] (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (y : I) :
    toward i f y ∈ causal I i := by
  refine ⟨rfl, fun x => ?_⟩
  by_cases hx : x = y
  · simp only [toward, ite_eq_left hx, ite_true]
    refine ⟨zero_le_one, ?_⟩
    rw [one_pow]
    refine (Finset.sum_congr rfl fun a ha => ?_).trans_le hf
    rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
  · simp only [toward, ite_eq_right hx]
    simp

theorem signal_toward [DecidableEq I] (i : Fin N) (f : Fin N → ℝ) (y : I) (σ : I → Spin N) :
    signal i (toward i f y) σ = -Complex.I * look (null i f) y σ := by
  rw [signal, Finset.sum_eq_single_of_mem y (Finset.mem_univ y) fun x _ hx => by
    rw [source_apply]
    exact Finset.sum_eq_zero fun a _ => by simp [toward, hx], source_apply, look, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = i
  · simp [toward, null, phase, ha]
  · simp only [toward, null, phase, ite_eq_right ha, ite_true]
    linear_combination ((f a : ℂ) * ((σ y).val a : ℂ)) * Complex.I_sq

/-- The polynomial of the optional labels with a shift of the fixed ones. -/
def offer (u v : E → I) (J : E → ℝ) (w : ι → Fin N → ℂ) (x : ι → I) (c : ι → ℝ) (s t : ℂ) : ℂ :=
  average u v J fun σ => ∏ k, ((s + look (w k) (x k) σ) * (1 + t * (c k * look (w k) (x k) σ)))

theorem offer_bound (hJ : ∀ e, 0 ≤ J e) [Nonempty ι] {f : ι → Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) (x : ι → I) {c : ι → ℝ} (hc : ∀ k, 0 < c k)
    {r : ℝ} (hr : 0 < r) (ht : 0 < t.re) : offer u v J (fun k => null i (f k)) x c r t ≠ 0 := by
  classical
  have hI : Nonempty I := ⟨x (Classical.arbitrary ι)⟩
  let l : List (ℂ × (Axis I N → ℝ)) := Finset.univ.toList.flatMap fun k =>
    [(Complex.I * (r⁻¹ : ℝ), toward i (f k) (x k)), (Complex.I * (t * c k), toward i (f k) (x k))]
  have hprod {S : Type} [CommMonoid S] (φ : ℂ × (Axis I N → ℝ) → S) : (l.map φ).prod =
      ∏ k, (φ (Complex.I * (r⁻¹ : ℝ), toward i (f k) (x k)) *
        φ (Complex.I * (t * c k), toward i (f k) (x k))) := by
    have h (L : List ι) : ((L.flatMap fun k => [(Complex.I * (r⁻¹ : ℝ), toward i (f k) (x k)),
        (Complex.I * (t * c k), toward i (f k) (x k))]).map φ).prod =
          (L.map fun k => φ (Complex.I * (r⁻¹ : ℝ), toward i (f k) (x k)) *
            φ (Complex.I * (t * c k), toward i (f k) (x k))).prod := by
      induction L with
      | nil => rfl
      | cons k L ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
          List.prod_cons]; simp
    exact (h _).trans (Finset.prod_map_toList _ _)
  have hb := reading_causal (Product.admits_exchange i u v hJ) (l := l) fun p hp => by
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · refine ⟨?_, toward_causal (hf k) _⟩
      rw [Complex.I_mul_im, Complex.ofReal_re]
      exact inv_pos.mpr hr
    · refine ⟨?_, toward_causal (hf k) _⟩
      rw [Complex.I_mul_im, Complex.re_mul_ofReal]
      exact mul_pos ht (hc k)
  have hpos : 0 < (l.map fun p => p.1.im / ‖p.1‖).prod := by
    refine List.prod_pos fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have h1 : 0 < p.1.im := by
      obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rw [Complex.I_mul_im, Complex.ofReal_re]
        exact inv_pos.mpr hr
      · rw [Complex.I_mul_im, Complex.re_mul_ofReal]
        exact mul_pos ht (hc k)
    exact div_pos h1 (norm_pos_iff.mpr fun h => by simp [h] at h1)
  have hZ := LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he (σ : I → Spin N) : ∏ k, (((r : ℂ) + look (null i (f k)) (x k) σ) *
      (1 + t * (c k * look (null i (f k)) (x k) σ))) =
        (r : ℂ) ^ Fintype.card ι * reading i l σ := by
    rw [reading, hprod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [signal_toward]
    push_cast
    field_simp
    generalize look (null i (f k)) (x k) σ = L
    linear_combination (L * (1 + t * c k * L) + (r - Complex.I ^ 2 * L) * (t * c k * L)) *
      Complex.I_sq
  have hne : ∫ σ, reading i l σ * (Real.exp (exchange u v J σ) : ℂ) ∂prior I N ≠ 0 :=
    norm_pos_iff.mp ((mul_pos hpos hZ).trans_le hb)
  have h1 : offer u v J (fun k => null i (f k)) x c r t = (r : ℂ) ^ Fintype.card ι *
      average u v J (reading i l) := by
    rw [offer, ← Graph.Source.average_const_mul]
    exact congrArg _ (funext he)
  rw [h1]
  exact mul_ne_zero (pow_ne_zero _ hr') (div_ne_zero hne (Complex.ofReal_ne_zero.mpr hZ.ne'))

/-- The expansion in the optional labels. -/
theorem offer_expand (w : ι → Fin N → ℂ) (x : ι → I) (c : ι → ℝ) (s t : ℂ) :
    offer u v J w x c s t = ∑ S ∈ (Finset.univ : Finset ι).powerset, t ^ S.card *
      ((∏ k ∈ S, (c k : ℂ)) * average u v J fun σ => (∏ k, (s + look (w k) (x k) σ)) *
        ∏ k ∈ S, look (w k) (x k) σ) := by
  have he (σ : I → Spin N) : ∏ k, ((s + look (w k) (x k) σ) * (1 + t * (c k * look (w k) (x k) σ))) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset, (t ^ S.card * ∏ k ∈ S, (c k : ℂ)) *
        ((∏ k, (s + look (w k) (x k) σ)) * ∏ k ∈ S, look (w k) (x k) σ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  rw [offer, funext he, average_sum _ fun S _ => ?_]
  · exact Finset.sum_congr rfl fun S _ => by
      rw [Graph.Source.average_const_mul, mul_assoc]
  · exact continuous_const.mul ((continuous_finsetProd _ fun k _ =>
      continuous_const.add (continuous_look _ _)).mul (continuous_finsetProd _ fun k _ =>
        continuous_look _ _))

theorem continuous_offer (w : ι → Fin N → ℂ) (x : ι → I) (c : ι → ℝ) :
    Continuous fun p : ℝ × ℂ => offer u v J w x c p.1 p.2 := by
  have hf : Continuous fun p : (ℝ × ℂ) × (I → Spin N) =>
      (∏ k, (((p.1.1 : ℝ) + look (w k) (x k) p.2) * (1 + p.1.2 * (c k * look (w k) (x k) p.2)))) *
        (Real.exp (exchange u v J p.2) : ℂ) := by
    have hl (k : ι) : Continuous fun p : (ℝ × ℂ) × (I → Spin N) => look (w k) (x k) p.2 :=
      (continuous_look _ _).comp continuous_snd
    have hH : Continuous fun p : (ℝ × ℂ) × (I → Spin N) => exchange u v J p.2 :=
      (continuous_exchange (u := u) (v := v) (J := J) N).comp continuous_snd
    fun_prop
  have h := continuous_parametric_integral_of_continuous (μ := prior I N)
    (f := fun (p : ℝ × ℂ) σ => (∏ k, (((p.1 : ℝ) + look (w k) (x k) σ) *
      (1 + p.2 * (c k * look (w k) (x k) σ)))) * (Real.exp (exchange u v J σ) : ℂ)) hf isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h.div_const _

/-- The polynomial of the optional labels has no zero in the right half plane, unless the
mean of the fixed labels vanishes. -/
theorem offer_ne_zero (hJ : ∀ e, 0 ≤ J e) {f : ι → Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) (x : ι → I) {c : ι → ℝ} (hc : ∀ k, 0 < c k)
    (h0 : offer u v J (fun k => null i (f k)) x c 0 0 ≠ 0) (ht : 0 < t.re) :
    offer u v J (fun k => null i (f k)) x c 0 t ≠ 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 (t : ℂ) : offer u v J (fun k => null i (f k)) x c 0 t = average u v J fun _ : I → Spin N => (1 : ℂ) := by
      simp only [offer, Finset.univ_eq_empty, Finset.prod_empty]
    rw [h1] at h0 ⊢
    exact h0
  let F (m : ℕ) (t : ℂ) := offer u v J (fun k => null i (f k)) x c ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) t
  have hu (ρ : ℝ) (_ : 0 ≤ ρ) : TendstoUniformlyOn F (offer u v J (fun k => null i (f k)) x c 0) atTop
      (closedBall 0 ρ) := by
    have h := uniform_zero (G := fun (e : ℝ) t => offer u v J (fun k => null i (f k)) x c e t)
      (continuous_offer (u := u) (v := v) (J := J) (fun k => null i (f k)) x c)
      tendsto_one_div_add_atTop_nhds_zero_nat ρ
    simpa only [Complex.ofReal_zero] using h
  refine limit_ne_zero (U := {t : ℂ | 0 < t.re}) (isOpen_lt continuous_const
    Complex.continuous_re) (fun m => ?_) hu (.of_forall fun m z hz => ?_) h0 ht
  · simp only [F, offer_expand]
    exact Differentiable.fun_sum fun S _ => (differentiable_id.pow _).mul_const _
  · exact offer_bound hJ hf x hc Nat.one_div_pos_of_nat hz

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end

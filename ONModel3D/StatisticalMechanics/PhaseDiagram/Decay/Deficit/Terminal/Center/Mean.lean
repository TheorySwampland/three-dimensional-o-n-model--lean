module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center.Rest

/-! The projected table times the exponential adjustment gives the mean corrected
through order three, with one marked position and all suborders simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {s w A M u γ g : ℝ} {R r : ℕ} {p t : ℤ}
  {E H F : (SpinConfiguration N → ℝ) → ℝ} {J : Type} [DecidableEq J] [Fintype J]
  {X : J → Finset Site} {T B : Finset J} {e : J}
  (h : Input i j ν s w A M R r p E H F)
  (x : Range (slab s w R) A R r p X T e t u)

include h x

omit h x in
def flat (r : ℕ) (M : ℝ) : ℝ := (r:ℝ)^((0.002:ℝ)*r + M)

omit h x in
theorem flat_one (hr : 1 ≤ r) (hM : 1 ≤ M) : 1 ≤ flat r M :=
  Real.one_le_rpow (by exact_mod_cast hr) (by positivity)

omit h x in
theorem cost_le (hr : 1 ≤ r) :
    (r:ℝ)^(0.30:ℝ) ≤ 8*cost r := by
  have he := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr : (1:ℝ) ≤ r)
    (by norm_num : (0.30:ℝ) ≤ 0.34)
  unfold cost
  linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) (0.34:ℝ)]

theorem raw_price (hγ : γ ≤ 1/8) (hc : Fintype.card J ≤ 2*r) :
    Product X (jet F (signalAt i j ν R) (raw (state ν.toMeasure) E (signalAt i j ν R)))
      (flat r M) (rates r M (8*cost r) T e u γ) := by
  have hr := h.region.order
  have hr₁ := h.region.order'
  have hr₀ := zero_lt_one.trans_le hr₁
  have hM := h.prior.positive
  intro B
  rcases B.eq_empty_or_nonempty with rfl | hb
  · let : IsEmpty ↥(∅ : Finset J) := ⟨fun a => notMem_empty _ a.property⟩
    rw [amount,rect_size]
    simp only [jet_empty _ _ _ rfl,size,univ_unique,sum_singleton,Real.sqrt_sq_eq_abs,
      prod_empty,mul_one]
    exact h.mass.trans (flat_one hr hM)
  obtain ⟨a,t',hu,hu',hi⟩ := x.local_mark hb
  have hR : 1 ≤ R := (by norm_num : 1 ≤ 16).trans h.region.radius
  have hu₀ := (by positivity : (0:ℝ) < 1/R).trans_le hu
  have h₂ : Fintype.card ↥B ≤ 2*r := by simpa using (card_le_univ B).trans hc
  have hm := h.marked.le h₂ (x.local_positions (B := B)) hu hu' a hi
  rw [amount,rates_prod]
  rw [funext (jet_raw (state ν.toMeasure) E F (signalAt i j ν R) B)]
  rw [Fintype.card_coe,Real.sqrt_eq_rpow] at hm
  refine hm.trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge hu₀ hu' (by linarith))
    (by positivity) (by unfold flat cost; positivity)
  have ht : (#(localT B T):ℝ) ≤ #(B ∩ insert e T) := by exact_mod_cast local_count e
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (cost_le hr) #B) (by unfold flat; positivity :
      0 ≤ flat r M)) (by positivity : 0 ≤ (r:ℝ)^(pay M * #(B ∩ insert e T))))
  rw [flat,← Real.rpow_mul_natCast hr₀.le,← Real.rpow_add hr₀,← Real.rpow_add hr₀]
  refine Real.rpow_le_rpow_of_exponent_le hr₁ ?_
  unfold pay
  nlinarith [Nat.cast_nonneg (α := ℝ) #(B ∩ insert e T)]

omit h x in
/-- The marked position is omitted from the ordinary factors. All unmarked
ordinary positions are enlarged to the same core. -/
def enlarge (D : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ) (X : J → Finset Site)
    (T : Finset J) (e : J) (a : J) : Finset Site :=
  if a ∈ ordinary T e then core D A R r p else X a

omit h in
theorem enlarged :
    let Y := enlarge (slab s w R) A R r p X T e
    Range (slab s w R) A R r p Y T e t u ∧ (∀ a, X a ⊆ Y a) ∧
      (∀ a ∈ ordinary T e, Y a = core (slab s w R) A R r p) := by
  intro Y
  have he : e ∉ ordinary T e := fun h => mem_compl.mp h (mem_insert_self _ _)
  refine ⟨⟨fun a => ?_,by simpa [Y,enlarge,he] using x.level,x.lower,x.upper⟩,
    fun a => ?_,fun _ ha => ite_eq_left ha⟩
  · unfold Y enlarge
    split_ifs with ha
    · have hm : a ∉ T := fun ht => mem_compl.mp ha (mem_insert_of_mem ht)
      rw [portion,ite_eq_right hm]
    · exact x.positions a
  · unfold Y enlarge
    split_ifs with ha
    · exact (portion_fits x.positions).short a fun ht => mem_compl.mp ha (mem_insert_of_mem ht)
    · exact subset_rfl


/-- Formula (12), including all subsets of the labelled slots. -/
theorem mean_product (hγ : γ ≤ 1/8) (hc : Fintype.card J ≤ 2*r) :
    Product X (meanTable (fun k => k ≤ 3) H F (signalAt i j ν R))
      (flat r M) (rates r M (16*cost r) T e u γ) := by
  let Y := enlarge (slab s w R) A R r p X T e
  obtain ⟨hy,hxy,hy'⟩ := enlarged x
  have h₁ := (raw_price h hy hγ hc).mul (adjustment_product h hy hγ hc hy')
  rw [mul_one,rates_mul,show 2*(8*cost r) = 16*cost r by ring] at h₁
  rw [← jet_mean h.linear (fun k => k ≤ 3),
    jet_change h.linear _ (raw (state ν.toMeasure) E (signalAt i j ν R))]
  intro B
  exact (rect_mono (fun a : ↥B => hxy a.val) _).trans (h₁ B)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Causal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle

/-! The stable polynomials of the planar charges, continuity/cone-source.md. For fixed
positive labels `P` the mean of `P` times the power `P.card` of a combination of negative
labels has nonnegative coefficients (`average_outer`) and no zero when all variables lie
in the upper half plane, unless it vanishes identically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open MeasureTheory Filter
open scoped Topology ComplexConjugate
open StatisticalMechanics.LeeYang (prior partition signal causal series_integral)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags)
open Product

variable {I E B : Type*} [Fintype I] [Fintype E] [Fintype B] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {P : Multiset (I → ℝ)} {g : B → I → ℝ} {y : B → ℂ} {α β : B → ℝ}

/-- Only the power of total charge zero contributes to an exponential. -/
theorem average_exp (hij : i ≠ j) (P : Multiset (I → ℝ)) (g : B → I → ℝ) (y : B → ℂ) (c : ℂ) :
    average u v J (fun σ => labels i j P 0 σ * Complex.exp (c * outer i j g y σ)) =
      c ^ P.card / P.card.factorial *
        average u v J (fun σ => labels i j P 0 σ * outer i j g y σ ^ P.card) := by
  let W (σ : I → Spin N) := labels i j P 0 σ * (Real.exp (exchange u v J σ) : ℂ)
  have hW : Continuous W := (continuous_labels i j P 0).mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_exchange (u := u) (v := v) (J := J) N)))
  have hZ : (partition (exchange (N := N) u v J) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  have hm (m : ℕ) : (∫ σ, outer i j g y σ ^ m * W σ ∂prior I N) =
      partition (exchange (N := N) u v J) *
        average u v J (fun σ => labels i j P 0 σ * outer i j g y σ ^ m) := by
    rw [average, mul_div_cancel₀ _ hZ]
    exact integral_congr_ae (.of_forall fun σ => by simp only [W]; ring)
  have h := series_integral (continuous_outer (N := N) i j g y) hW c
  rw [tsum_eq_single P.card fun m hne => by
    rw [hm, average_outer hij, Finset.sum_eq_zero fun s _ => by
      rw [table_zero hij (by simpa using hne.symm), Complex.ofReal_zero, mul_zero],
      mul_zero, mul_zero], hm] at h
  rw [average, div_eq_iff hZ]
  refine Eq.trans ?_ (h.symm.trans (by ring))
  exact integral_congr_ae (.of_forall fun σ => by simp only [W]; ring)

/-- The combination of windows with real coefficients. -/
def combine (α : B → ℝ) (g : B → I → ℝ) : I → ℝ := ∑ b, α b • g b

omit [Fintype I] in
theorem combine_nonneg (hα : ∀ b, 0 ≤ α b) (hg : ∀ b, 0 ≤ g b) : 0 ≤ combine α g :=
  Finset.sum_nonneg fun b _ => smul_nonneg (hα b) (hg b)

theorem value_combine (α : B → ℝ) (g : B → I → ℝ) (σ : I → Spin N) :
    value i j (combine α g) σ = ∑ b, (α b : ℂ) * value i j (g b) σ := by
  simp only [value, combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring

theorem signal_outer (hij : i ≠ j) (α : B → ℝ) (g : B → I → ℝ) (σ : I → Spin N) :
    signal i (ray i j (-1) (combine α g)) σ =
      -Complex.I * outer i j g (fun b => (α b : ℂ)) σ := by
  rw [signal_minus hij, value_combine, outer, map_sum]
  simp only [map_mul, Complex.conj_ofReal]

omit [Fintype B] [Fintype I] in
theorem ray_none (s : ℝ) (f : I → ℝ) : ray (N := N) i j s f none = 0 := by simp [ray]

/-- The source function of the positive labels in the direction of negative windows. -/
theorem source_outer (hij : i ≠ j) (L : List (I → ℝ)) (α β : B → ℝ) (g : B → I → ℝ) (t : ℂ) :
    source (exchange u v J) i [] (rays i j L []) (ray i j (-1) (combine α g)) 0 0
        (ray i j (-1) (combine β g)) t =
      partition (exchange (N := N) u v J) * (-Complex.I) ^ L.length *
        ((-Complex.I) ^ L.length / L.length.factorial *
          average u v J (fun σ => labels i j L 0 σ *
            outer i j g (fun b => (α b : ℂ) + t * β b) σ ^ L.length)) := by
  have hZ : (partition (exchange (N := N) u v J) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  have h := average_exp (u := u) (v := v) (J := J) hij L g (fun b => (α b : ℂ) + t * β b)
    (-Complex.I)
  rw [Multiset.coe_card] at h
  rw [← h, average, mul_right_comm, mul_div_cancel₀ _ hZ, ← integral_mul_const, source]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have ho : outer i j g (fun b => (α b : ℂ) + t * β b) σ =
      outer i j g (fun b => (α b : ℂ)) σ + t * outer i j g (fun b => (β b : ℂ)) σ := by
    simp only [outer, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simp only [weight, signal_outer hij, tags_rays hij, slopes, List.map_nil, List.prod_nil, zero_mul,
    add_zero, one_mul, mul_one, List.length_nil, Multiset.coe_nil]
  rw [ho, mul_add, Complex.exp_add, show t * (-Complex.I * outer i j g (fun b => (β b : ℂ)) σ) =
    -Complex.I * (t * outer i j g (fun b => (β b : ℂ)) σ) by ring]
  ring

theorem outer_smul (c : ℂ) (y : B → ℂ) (σ : I → Spin N) :
    outer i j g (fun b => c * y b) σ = c * outer i j g y σ := by
  simp only [outer, Finset.mul_sum, mul_assoc]

/-- The polynomial of the negative labels is stable or zero. -/
theorem outer_ne_zero (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hP : ∀ f ∈ P, 0 ≤ f)
    (hg : ∀ b, 0 ≤ g b) (hy : ∀ b, 0 < (y b).im) {y' : B → ℂ}
    (h : average u v J (fun σ => labels i j P 0 σ * outer i j g y' σ ^ P.card) ≠ 0) :
    average u v J (fun σ => labels i j P 0 σ * outer i j g y σ ^ P.card) ≠ 0 := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have h0 (y : B → ℂ) (σ : I → Spin N) : outer i j g y σ = 0 := by simp [outer, value]
    simp only [h0] at h ⊢
    exact h
  let Ψ (y : B → ℂ) := average u v J (fun σ => labels i j P 0 σ * outer i j g y σ ^ P.card)
  have hΨ (y : B → ℂ) : Ψ y = _ := average_outer hij P g y P.card
  let α b := (y b).re
  let β b := (y b).im
  have hβ : Ψ (fun b => (β b : ℂ)) ≠ 0 := by
    have hs : ∃ s : Fin P.card → B,
        table u v J i j P (Finset.univ.val.map fun m => g (s m)) ≠ 0 := by
      by_contra! hn
      refine h ((hΨ y').trans (Finset.sum_eq_zero fun s _ => ?_))
      rw [hn s, Complex.ofReal_zero, mul_zero]
    obtain ⟨s₀, hs⟩ := hs
    have hn (s : Fin P.card → B) :
        0 ≤ table u v J i j P (Finset.univ.val.map fun m => g (s m)) :=
      table_nonneg hij hJ hP fun f hf => by
        obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hf
        exact hg _
    have he : Ψ (fun b => (β b : ℂ)) = ((∑ s : Fin P.card → B, (∏ m, β (s m)) *
        table u v J i j P (Finset.univ.val.map fun m => g (s m)) : ℝ) : ℂ) := by
      rw [hΨ]
      push_cast
      rfl
    rw [he]
    refine Complex.ofReal_ne_zero.mpr (Finset.sum_pos' (fun s _ => mul_nonneg
      (Finset.prod_nonneg fun m _ => (hy _).le) (hn s)) ⟨s₀, Finset.mem_univ _, mul_pos
        (Finset.prod_pos fun m _ => hy _) ((hn s₀).lt_of_ne' hs)⟩).ne'
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, Ψ (fun b => (r : ℂ) * α b + β b) ≠ 0 ∧ 0 < r := by
    have hc : Continuous fun r : ℝ => Ψ (fun b => (r : ℂ) * α b + β b) := by
      simp only [hΨ]
      fun_prop
    have h0 : ∀ᶠ r : ℝ in 𝓝 0, Ψ (fun b => (r : ℂ) * α b + β b) ≠ 0 :=
      hc.continuousAt.eventually_ne (by simpa using hβ)
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, Ψ (fun b => (r : ℂ) * α b + β b) ≠ 0 :=
      h0.filter_mono nhdsWithin_le_nhds
    exact (h1.and self_mem_nhdsWithin).exists
  have ha : Ψ (fun b => (α b : ℂ) + (r⁻¹ : ℂ) * β b) ≠ 0 := by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have he : (fun b => (r : ℂ) * α b + β b) = fun b => (r : ℂ) * (α b + (r⁻¹ : ℂ) * β b) := by
      funext b
      field_simp
    have hs : Ψ (fun b => (r : ℂ) * α b + β b) =
        (r : ℂ) ^ P.card * Ψ (fun b => (α b : ℂ) + (r⁻¹ : ℂ) * β b) := by
      simp only [Ψ, he, outer_smul, mul_pow, mul_left_comm _ ((r : ℂ) ^ P.card)]
      exact average_const_mul _ _
    exact right_ne_zero_of_mul (hs ▸ hr)
  induction P using Quotient.inductionOn with | _ L
  have hw (γ : B → ℝ) (hγ : ∀ b, 0 ≤ γ b) : ray i j (-1) (combine γ g) ∈ causal I i :=
    ray_causal hij (combine_nonneg hγ hg) (by simp)
  have hfac (t : ℂ) := source_outer (u := u) (v := v) (J := J) hij L α β g t
  have hn := source_ne_zero (admits_exchange i u v hJ) (l := []) (k := rays i j L [])
    (v := ray i j (-1) (combine α g)) (w := 0) (e := ray i j (-1) (combine β g)) (y := 0)
    (s := (r⁻¹ : ℂ)) (t := Complex.I) (ray_none _ _)
    ⟨rfl, fun x => by simp⟩ (hw β fun b => (hy b).le) (by simp)
    (rays_causal hij hP (by simp)) (Or.inr rfl) (by
      rw [hfac]
      have hI : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr
        (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)).ne')
          (pow_ne_zero _ hI)) (mul_ne_zero (div_ne_zero (pow_ne_zero _ hI)
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ha)) (by simp)
  rw [hfac] at hn
  have hf := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have he : (fun b => (α b : ℂ) + Complex.I * β b) = y := funext fun b => by
    rw [mul_comm]
    exact Complex.re_add_im (y b)
  rwa [he] at hf

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end

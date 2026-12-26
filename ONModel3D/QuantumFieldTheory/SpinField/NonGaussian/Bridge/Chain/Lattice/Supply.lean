module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Trial

/-! Every choice of sufficiently large free boxes turns rescaled continuous profiles into an admissible sequence of window experiments. The variance converges to the magnetic pairing of the leg profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Projection (shortage)
open Harmonic.Limit (Joint)
open Long.Profile (Scope)
open Marks (powerTime)
open scoped Topology ENNReal
variable {J ι : Type} [Fintype J] [DecidableEq J] {f : Filter ι} {v : ι → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η M M' t : ℝ} {L : ℕ}
  {ψ : J → Point 2 → ℝ} {A : Point 2 → ℝ} {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

/-- What a box has to satisfy at precision 1/(k+1). -/
structure Fine (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Point 2 → ℝ) (Ψ : Point 2 → ℝ)
    (T : ℕ → ℝ) (n k : ℕ) (Λ : Finset Site) : Prop where
  site : Nonempty ↥Λ
  pair : |legBox Λ ν n A A - legPair ν n A A| ≤ 1/((k:ℝ)+1)
  short : shortage (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n A)) 1 ≤ 1/((k:ℝ)+1)
  time : ∀ m ≤ k, powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n A))
    (inside Λ (mark ν n Ψ)) 1 m ≤ T m

theorem fine_boxes_on {P : ℕ → Prop} (h : Joint ν η f v)
    (hw : Scope ν η P) (hv : ∀ᶠ i in f, P (v i))
    (hη : 0 < η) (hη' : η < 1/8) (hA : Bump A M L) {Ψ : Point 2 → ℝ} (hΨ : Bump Ψ M' L) :
    ∃ T : ℕ → ℝ, (∀ m, 0 ≤ T m) ∧ ∃ Λ₀ : ι → Finset Site, ∀ k, ∀ᶠ i in f, ∀ Λ, Λ₀ i ⊆ Λ →
      Fine ν A Ψ T (v i) k Λ := by
  have hν := h.free
  choose T hT ht using mark_time_on hν hw hη hη' hA hΨ
  refine ⟨T,hT,boxes h.grows (fun k i Λ => Fine ν A Ψ T (v i) k Λ) fun k => ?_⟩
  have hk : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
  have h₁ := h.grows.eventually (leg_shortage_on hν hw.quiet hw.selected hη.le hA hk)
  have h₂ := h.grows.eventually ((eventually_all_finset (Finset.range (k+1))).mpr fun m _ => ht m)
  filter_upwards [h₁,h₂,hv] with i a₁ a₂ hs
  have h₃ := (legBox_limit hν (v i) hA.support hA.support).eventually (Metric.closedBall_mem_nhds _ hk)
  have h₄ : ∀ᶠ Λ in atTop, ∀ m ∈ Finset.range (k+1), powerTime (freeGraph betaChi_pos.le Λ)
      (inside Λ (leg ν (v i) A)) (inside Λ (mark ν (v i) Ψ)) 1 m ≤ T m :=
    (eventually_all_finset _).mpr fun m hm => a₂ m hm hs
  filter_upwards [a₁ hs,h₃,h₄,eventually_ge_atTop {(0:Site)}] with Λ b₁ b₂ b₃ b₄
  exact ⟨⟨⟨0,b₄ (Finset.mem_singleton_self _)⟩⟩,b₂,b₁,fun m hm => b₃ m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))⟩

theorem fine_boxes (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (hA : Bump A M L) {Ψ : Point 2 → ℝ} (hΨ : Bump Ψ M' L) :
    ∃ T : ℕ → ℝ, (∀ m, 0 ≤ T m) ∧ ∃ Λ₀ : ι → Finset Site, ∀ k, ∀ᶠ i in f, ∀ Λ, Λ₀ i ⊆ Λ →
      Fine ν A Ψ T (v i) k Λ :=
  fine_boxes_on h (Scope.of_vanishing h.free hF hW hη hη') h.selected hη hη' hA hΨ

omit [Fintype J] [DecidableEq J] in
/-- Countably many choices of boxes have a common enlargement. -/
theorem common (hv : Tendsto v f atTop) (Ω : ℕ → ι → Finset Site) :
    ∃ Λ₀ : ι → Finset Site, ∀ k, ∀ᶠ i in f, Ω k i ⊆ Λ₀ i := by
  obtain ⟨Λ₀,h⟩ := boxes hv (fun k i Λ => Ω k i ⊆ Λ) fun k => .of_forall fun i => eventually_ge_atTop (Ω k i)
  exact ⟨Λ₀,fun k => (h k).mono fun i hi => hi _ subset_rfl⟩

/-- Rescaled windows give an admissible sequence in all sufficiently large boxes. -/
theorem supply_on {P : ℕ → Prop} [f.NeBot] (h : Joint ν η f v)
    (hw : Scope ν η P) (hv : ∀ᶠ i in f, P (v i))
    (hη : 0 < η) (hη' : η < 1/8) (hc : Continuous A) (hz : A ≠ 0) (hA : Bump A M L)
    (hψ : ∀ j, Bump (ψ j) M' L) (ht : 0 < t) (ha : Apart ψ t) :
    ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in f, Λ₀ i ⊆ Λ i) →
      Signed.Sequence (fun i => trial h.free hA hψ (Λ i) (v i)) f ∧
      (∀ᶠ i in f, 0 < legBox (Λ i) ν (v i) A A) ∧
      Tendsto (fun i => legBox (Λ i) ν (v i) A A) f (𝓝 (pairing ν f v A A)) := by
  have hν := h.free
  have hl₀ (Λ : Finset Site) (n : ℕ) : 0 ≤ inside Λ (leg ν n A) := fun x => leg_nonneg hν hA x.val
  have hΨ : Bump (∑ j, ψ j) (∑ _j : J, M') L := Bump.sum Finset.univ fun j _ => hψ j
  have hm₀ (Λ : Finset Site) (n : ℕ) : 0 ≤ inside Λ (mark ν n (∑ j, ψ j)) := fun x => mark_nonneg hν hΨ x.val
  obtain ⟨T,hT,Λ₀,hΛ₀⟩ := fine_boxes_on h hw hv hη hη' hA hΨ
  have hp := pairing_pos h hη.le hc hA.nonneg (Nat.cast_nonneg L) hA.support hz
  have hl := (legPair_limit h hη.le hc hc (Nat.cast_nonneg L) hA.support hA.support).2
  obtain ⟨C,hC,hcon⟩ := hw.control hν hη'
  refine ⟨Λ₀,fun Λ hΛ => ?_⟩
  have hfine (k : ℕ) : ∀ᶠ i in f, Fine ν A (∑ j, ψ j) T (v i) k (Λ i) := by
    filter_upwards [hΛ₀ k,hΛ] with i h₁ h₂ using h₁ _ h₂
  have hsmall {x : ι → ℝ} (hx : ∀ k : ℕ, ∀ᶠ i in f, |x i| ≤ 1/((k:ℝ)+1)) : Tendsto x f (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    filter_upwards [hx k] with i hi
    rw [Real.dist_eq,sub_zero]
    exact hi.trans_lt hk
  have hlim : Tendsto (fun i => legBox (Λ i) ν (v i) A A) f (𝓝 (pairing ν f v A A)) := by
    have := (hsmall (x := fun i => legBox (Λ i) ν (v i) A A - legPair ν (v i) A A) fun k =>
      (hfine k).mono fun i hi => hi.pair).add hl
    simpa only [sub_add_cancel,zero_add] using this
  have hpos : ∀ᶠ i in f, 0 < legBox (Λ i) ν (v i) A A := hlim.eventually (lt_mem_nhds hp)
  have hhalf : ∀ᶠ i in f, pairing ν f v A A/2 < legBox (Λ i) ν (v i) A A :=
    hlim.eventually (lt_mem_nhds (half_lt_self hp))
  have hshort : Tendsto (fun i => shortage (freeGraph betaChi_pos.le (Λ i))
      (inside (Λ i) (leg ν (v i) A)) 1) f (𝓝 0) := hsmall fun k => (hfine k).mono fun i hi => by
    rw [abs_of_nonneg (Projection.shortage_nonneg _ (hl₀ _ _) _)]
    exact hi.short
  refine ⟨⟨?_,fun m => ?_,fun S => ?_⟩,hpos,hlim⟩
  · have hs := (hshort.div (hlim.pow 2) (by positivity)).const_sub 1
    rw [zero_div,sub_zero] at hs
    refine hs.congr' ?_
    filter_upwards [hpos] with i hi
    rw [trial_eq hν hA hψ hi]
    change _ = family (freeGraph betaChi_pos.le (Λ i)) (base (Λ i) ν (v i) A) 2 1
    have h₁ : shortage (freeGraph betaChi_pos.le (Λ i)) (base (Λ i) ν (v i) A) 1 =
        1 - family (freeGraph betaChi_pos.le (Λ i)) (base (Λ i) ν (v i) A) 2 1 := by
      rw [shortage,base_unit hi,one_pow]
    have h₂ : shortage (freeGraph betaChi_pos.le (Λ i)) (base (Λ i) ν (v i) A) 1 =
        shortage (freeGraph betaChi_pos.le (Λ i)) (inside (Λ i) (leg ν (v i) A)) 1 /
          legBox (Λ i) ν (v i) A A^2 := by
      rw [base,shortage_smul,inv_pow,show Real.sqrt (legBox (Λ i) ν (v i) A A)^4 =
        (Real.sqrt (legBox (Λ i) ν (v i) A A)^2)^2 by ring,Real.sq_sqrt hi.le,div_eq_inv_mul]
    change 1 - shortage (freeGraph betaChi_pos.le (Λ i)) (inside (Λ i) (leg ν (v i) A)) 1 /
      legBox (Λ i) ν (v i) A A^2 = _
    rw [← h₂,h₁]
    ring
  · refine ⟨2/pairing ν f v A A*T m,?_⟩
    filter_upwards [hpos,hhalf,hfine m] with i hi hh hf
    rw [trial_eq hν hA hψ hi]
    change powerTime (freeGraph betaChi_pos.le (Λ i)) (base (Λ i) ν (v i) A)
      (inside (Λ i) (mark ν (v i) (∑ j, ψ j))) 1 m ≤ _
    rw [base,powerTime_smul _ (hl₀ _ _) (hm₀ _ _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _)),inv_pow,Real.sq_sqrt hi.le]
    refine mul_le_mul ?_ (hf.time m le_rfl) (Marks.integral_nonneg _ _ _ fun r _ hr =>
      pow_nonneg (Marks.dose_nonneg (hm₀ _ _) hr) m) (by positivity)
    rw [inv_eq_one_div,div_le_div_iff₀ hi hp]
    linarith only [hh]
  · have ht' : 0 < min t 1 := lt_min ht one_pos
    obtain ⟨K,hK,hbound⟩ := vacuum_bound_on hν hcon hC ht' (min_le_right _ _) hψ
      (fun j k hjk X Y hX hY => (min_le_left _ _).trans (ha j k hjk X Y hX hY)) S
    refine ⟨K,?_⟩
    filter_upwards [hpos,h.grows.eventually hbound,hv,hfine 0] with i hi hk hs hf
    rw [trial_eq hν hA hψ hi]
    exact hk hs (Λ i) hf.site

theorem supply [f.NeBot] (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (hc : Continuous A) (hz : A ≠ 0) (hA : Bump A M L)
    (hψ : ∀ j, Bump (ψ j) M' L) (ht : 0 < t) (ha : Apart ψ t) :
    ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in f, Λ₀ i ⊆ Λ i) →
      Signed.Sequence (fun i => trial h.free hA hψ (Λ i) (v i)) f ∧
      (∀ᶠ i in f, 0 < legBox (Λ i) ν (v i) A A) ∧
      Tendsto (fun i => legBox (Λ i) ν (v i) A A) f (𝓝 (pairing ν f v A A)) :=
  supply_on h (Scope.of_vanishing h.free hF hW hη hη') h.selected hη hη'
    hc hz hA hψ ht ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end

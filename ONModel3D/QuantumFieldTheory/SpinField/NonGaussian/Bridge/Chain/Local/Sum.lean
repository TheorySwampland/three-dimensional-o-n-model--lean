module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Settle

/-! The limits of the sums over all paths along the common scale, for windows which are separated from each other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk weigh_swap run_perm)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ a b : Point 2 → ℝ} {x : Point 2}

/-- A continuous nonnegative window in the closed ball of radius r. -/
structure Spread (r : ℝ) (π : Point 2 → ℝ) : Prop where
  continuous : Continuous π
  nonneg : 0 ≤ π
  inside : ∀ X, π X ≠ 0 → ‖X‖ ≤ r

/-- Two windows at distance at least δ. -/
def Far (δ : ℝ) (π φ : Point 2 → ℝ) : Prop := ∀ X Y, π X ≠ 0 → φ Y ≠ 0 → δ ≤ dist X Y

theorem Far.symm (h : Far δ π φ) : Far δ φ π := fun X Y hX hY => by
  rw [dist_comm]
  exact h Y X hY hX

theorem Spread.around (h : Spread r φ) (hf : Far δ π φ) (hx : π x ≠ 0) : Around r δ x φ :=
  ⟨h.continuous,h.nonneg,h.inside,fun Y hY => hf.symm Y x hY hx⟩

theorem Spread.bump (h : Spread r φ) : ∃ (M : ℝ) (L : ℕ), Bump φ M L := by
  obtain ⟨M,hM⟩ := h.continuous.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r)
    fun z hz => by_contra fun hn => hz (mem_closedBall_zero_iff.mpr (h.inside z hn)))
  obtain ⟨L,hL⟩ := exists_nat_ge r
  exact ⟨M,L,h.nonneg,fun X => (le_abs_self _).trans (hM X),fun X hX => (h.inside X hX).trans hL⟩

theorem Spread.add (h : Spread r φ) (h' : Spread r χ) : Spread r (φ+χ) := by
  refine ⟨h.continuous.add h'.continuous,add_nonneg h.nonneg h'.nonneg,fun X hX => ?_⟩
  by_contra hn
  have h₁ : φ X = 0 := by_contra fun k => hn (h.inside X k)
  have h₂ : χ X = 0 := by_contra fun k => hn (h'.inside X k)
  exact hX (by rw [Pi.add_apply,h₁,h₂,add_zero])

theorem Far.add (h : Far δ π φ) (h' : Far δ π χ) : Far δ π (φ+χ) := fun X Y hX hY => by
  by_contra hn
  have h₁ : φ Y = 0 := by_contra fun k => hn (h X Y hX k)
  have h₂ : χ Y = 0 := by_contra fun k => hn (h' X Y hX k)
  exact hY (by rw [Pi.add_apply,h₁,h₂,add_zero])

/-- The marks φ, χ and their sum. -/
def three (φ χ : Point 2 → ℝ) : ℕ → Point 2 → ℝ
  | 0 => φ
  | 1 => χ
  | _ => φ+χ

theorem cast (hπ : Spread r π) (h₀ : π ≠ 0) (hφ : Spread r φ) (hχ : Spread r χ) (ha : Leg t a) (hb : Leg t b)
    (h₁ : Far δ π φ) (h₂ : Far δ π χ) (hr : r < t) (hδ : 0 < δ) : Cast t r δ π ![a,b] (three φ χ) := by
  refine ⟨hr,hδ,hπ.continuous,hπ.nonneg,h₀,hπ.inside,fun p => by fin_cases p; exacts [ha,hb],fun k X hX => ?_,?_⟩
  · match k with
    | 0 => exact hφ.around h₁ hX
    | 1 => exact hχ.around h₂ hX
    | _+2 => exact (hφ.add hχ).around (h₁.add h₂) hX
  · obtain ⟨M,L,hB⟩ := hφ.bump
    obtain ⟨M',L',hB'⟩ := hχ.bump
    refine ⟨M+M',max L L',fun k => ?_⟩
    have h₃ := hB.enlarge (le_add_of_nonneg_right hB'.scale_nonneg) (le_max_left L L')
    have h₄ := hB'.enlarge (le_add_of_nonneg_left hB.scale_nonneg) (le_max_right L L')
    match k with
    | 0 => exact h₃
    | 1 => exact h₄
    | _+2 => exact (hB.enlarge le_rfl (le_max_left L L')).add (hB'.enlarge le_rfl (le_max_right L L'))

theorem mark_plus (Λ : Finset Site) (n : ℕ) (φ χ : Point 2 → ℝ) :
    inside Λ (mark ν n (φ+χ)) = inside Λ (mark ν n φ)+inside Λ (mark ν n χ) := funext fun z => by
  change (φ+χ) (point n z.val)/_ = φ _/_+χ _/_
  rw [Pi.add_apply,add_div]

theorem weigh_add {I : Type} [Fintype I] (a F G : I → ℝ) : weigh a (fun i => F i+G i) = weigh a F+weigh a G := by
  simp only [weigh,mul_add,Finset.sum_add_distrib]

theorem arms_swap (Λ : Finset Site) (n : ℕ) (π φ χ b : Point 2 → ℝ) :
    armsSum Λ ν n π b χ φ b = armsSum Λ ν n π b φ χ b := by
  refine congrArg (weigh _) (funext fun x => ?_)
  have e (y c y' c') : walk (freeGraph betaChi_pos.le Λ) [(x,y),(y,c),(x,y'),(y',c')] =
      walk (freeGraph betaChi_pos.le Λ) [(x,y'),(y',c'),(x,y),(y,c)] := congrArg (Site.nu _)
    (run_perm _ (List.perm_append_comm (l₁ := [(x,y),(y,c)]) (l₂ := [(x,y'),(y',c')])))
  refine Eq.trans (congrArg (weigh _) (funext fun y => weigh_swap _ _ _)) ((weigh_swap _ _ _).trans ?_)
  refine congrArg (weigh _) (funext fun z => ?_)
  refine Eq.trans (congrArg (weigh _) (funext fun y => weigh_swap _ _ _)) ((weigh_swap _ _ _).trans ?_)
  exact congrArg (weigh _) (funext fun c' => congrArg (weigh _) (funext fun y => congrArg (weigh _) (funext fun c => e y c z c')))

theorem arms_plus (Λ : Finset Site) (n : ℕ) (π φ χ b : Point 2 → ℝ) :
    armsSum Λ ν n π b (φ+χ) (φ+χ) b = armsSum Λ ν n π b φ φ b+armsSum Λ ν n π b χ χ b+2*armsSum Λ ν n π b φ χ b := by
  have h := arms_swap (ν := ν) Λ n π φ χ b
  rw [two_mul]
  nth_rw 2 [← h]
  simp only [armsSum,mark_plus,weigh_plus,weigh_add]
  ring

theorem sum_zero (Λ : Finset Site) (n : ℕ) (F : ↥Λ → ℝ) : weigh (inside Λ (mark ν n (0 : Point 2 → ℝ))) F = 0 :=
  Finset.sum_eq_zero fun x _ => by
    change (0:ℝ)/_*F x = 0
    rw [zero_div,zero_mul]

variable (W : World ν η U v)
include W

theorem plain_limits (hπ : Spread r π) (hb : Leg t b) (hr : r < t) : ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site,
    (∀ᶠ i in U, Λ₀ i ⊆ Λ i) → Tendsto (fun i => plainSum (Λ i) ν (v i) π b b) U (𝓝 (∫ X, π X*(legsValue ν U v b b X/2))) := by
  by_cases h₀ : π = 0
  · refine ⟨fun _ => ∅,fun Λ _ => ?_⟩
    simp only [h₀,plainSum,sum_zero,Pi.zero_apply,zero_mul,integral_zero]
    exact tendsto_const_nhds
  have hz : Spread r (0 : Point 2 → ℝ) := ⟨continuous_const,le_rfl,fun X hX => absurd rfl hX⟩
  have hf : Far 1 π (0 : Point 2 → ℝ) := fun X Y _ hY => absurd rfl hY
  have C := cast hπ h₀ hz hz hb hb hf hf hr one_pos
  obtain ⟨Λ₀,hΛ⟩ := furnish W C
  refine ⟨Λ₀,fun Λ h => ?_⟩
  obtain ⟨H⟩ := hΛ Λ h
  rw [← H.push,tendsto_map'_iff]
  exact H.plain W C 0

/-- Two marks in separated windows. -/
theorem cross_limits (hπ : Spread r π) (hφ : Spread r φ) (hf : Far δ π φ) (ha : Leg t a) (hb : Leg t b) (hr : r < t)
    (hδ : 0 < δ) : ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
      Tendsto (fun i => crossSum (Λ i) ν (v i) π a φ b) U (𝓝 (∫ X, π X*((∫ y, φ y*crossValue ν U v a b X y)/4))) := by
  by_cases h₀ : π = 0
  · refine ⟨fun _ => ∅,fun Λ _ => ?_⟩
    simp only [h₀,crossSum,sum_zero,Pi.zero_apply,zero_mul,integral_zero]
    exact tendsto_const_nhds
  have C := cast hπ h₀ hφ hφ ha hb hf hf hr hδ
  obtain ⟨Λ₀,hΛ⟩ := furnish W C
  refine ⟨Λ₀,fun Λ h => ?_⟩
  obtain ⟨H⟩ := hΛ Λ h
  rw [← H.push,tendsto_map'_iff]
  exact H.crossed W C 0 0 1

/-- Two arms of one mark. -/
theorem arms_limits (hπ : Spread r π) (hφ : Spread r φ) (hf : Far δ π φ) (hb : Leg t b) (hr : r < t) (hδ : 0 < δ) :
    ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
      Tendsto (fun i => armsSum (Λ i) ν (v i) π b φ φ b) U (𝓝 (∫ X, π X*(bothMass ν U v φ b X/16))) := by
  by_cases h₀ : π = 0
  · refine ⟨fun _ => ∅,fun Λ _ => ?_⟩
    simp only [h₀,armsSum,sum_zero,Pi.zero_apply,zero_mul,integral_zero]
    exact tendsto_const_nhds
  have C := cast hπ h₀ hφ hφ hb hb hf hf hr hδ
  obtain ⟨Λ₀,hΛ⟩ := furnish W C
  refine ⟨Λ₀,fun Λ h => ?_⟩
  obtain ⟨H⟩ := hΛ Λ h
  rw [← H.push,tendsto_map'_iff]
  exact H.arms W C 0 0

/-- Two arms with different marks which are separated from each other. -/
theorem split_limits (hπ : Spread r π) (hφ : Spread r φ) (hχ : Spread r χ) (h₁ : Far δ π φ) (h₂ : Far δ π χ)
    (h₃ : Far δ φ χ) (hb : Leg t b) (hr : r < t) (hδ : 0 < δ) :
    ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
      Tendsto (fun i => armsSum (Λ i) ν (v i) π b φ χ b) U (𝓝 (∫ X, π X*(splitMass ν U v φ χ b b X/16))) := by
  obtain ⟨Λ₁,g₁⟩ := arms_limits W hπ hφ h₁ hb hr hδ
  obtain ⟨Λ₂,g₂⟩ := arms_limits W hπ hχ h₂ hb hr hδ
  obtain ⟨Λ₃,g₃⟩ := arms_limits W hπ (hφ.add hχ) (h₁.add h₂) hb hr hδ
  refine ⟨fun i => Λ₁ i ∪ (Λ₂ i ∪ Λ₃ i),fun Λ h => ?_⟩
  have l₁ := g₁ Λ (h.mono fun i hi => Finset.subset_union_left.trans hi)
  have l₂ := g₂ Λ (h.mono fun i hi => (Finset.subset_union_left.trans Finset.subset_union_right).trans hi)
  have l₃ := g₃ Λ (h.mono fun i hi => (Finset.subset_union_right.trans Finset.subset_union_right).trans hi)
  have hi {ψ : Point 2 → ℝ} (hψ : Spread r ψ) (hf : Far δ π ψ) : Integrable fun X => π X*(bothMass ν U v ψ b X/16) := by
    by_cases h₀ : π = 0
    · simp [h₀]
    have C := cast hπ h₀ hψ hψ hb hb hf hf hr hδ
    refine (C.product fun X hX => (both_continuous W (C.mark_closed hX 0) hb hδ hr).div_const 16).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun X hX => ?_)
    by_contra hn
    exact hX (mem_closedBall_zero_iff.mpr (hπ.inside X (left_ne_zero_of_mul hn)))
  have e : ∫ X, π X*(splitMass ν U v φ χ b b X/16) = ((∫ X, π X*(bothMass ν U v (φ+χ) b X/16))-
      (∫ X, π X*(bothMass ν U v φ b X/16))-∫ X, π X*(bothMass ν U v χ b X/16))/2 := by
    rw [← (integral_three (hi (hφ.add hχ) (h₁.add h₂)) (hi hφ h₁) (hi hχ h₂)).2,← integral_div]
    refine integral_congr_ae (.of_forall fun X => ?_)
    by_cases hX : π X = 0
    · simp [hX]
    · simp only
      rw [bothMass_polar W (hφ.around h₁ hX) (hχ.around h₂ hX) hb hδ hr ((hπ.inside X hX).trans_lt hr) h₃]
      ring
  rw [e]
  refine (((l₃.sub l₁).sub l₂).div_const 2).congr fun i => ?_
  rw [arms_plus]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end

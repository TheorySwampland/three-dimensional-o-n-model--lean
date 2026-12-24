module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Mean

/-! In a finite region with positive exterior signs the mean over the signs is a
smooth function of finitely many sites of the environment. The weights of the
signs are quotients of exponentials of polynomials in the amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope

open MeasureTheory
open Local (Reads Tables pairLaw star reads_score single)
open Mark (Axes)
open Color (amplitude paint swirlAt IsSmooth covered)
open PhaseDiagram (LatticeBond)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {A B Λ : Finset Site}
  {H : SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ} {x : Site}

theorem continuous_amplitude (u : SpinSpace N) (x : Site) :
    Continuous fun η : SpinConfiguration N => amplitude u η x :=
  (continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply x))).abs

/-- The mean of one colour in a region is a quotient of finite sums. -/
theorem single_eq (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) : ∫ ω, F ω ∂(single β s (some Λ) a).toMeasure =
      (∑ b : ↥Λ → Bool, F (Frozen.merge (fun _ => true) b) * Real.exp (Frozen.energy Λ
        (Frozen.bond β a) (Frozen.site s a) (Frozen.merge (fun _ => true) b))) /
        Frozen.partition Λ (Frozen.bond β a) (Frozen.site s a) fun _ => true := by
  rw [Local.integral_some _ _ _ _ hF, Frozen.plus, Frozen.sample_eq]

theorem continuous_single (β s : ℝ) (Λ : Finset Site) (u : SpinSpace N) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) : Continuous fun η : SpinConfiguration N =>
      ∫ ω, F ω ∂(single β s (some Λ) (amplitude u η)).toMeasure := by
  have ha := continuous_amplitude u
  have he (ω : Site → Bool) : Continuous fun η : SpinConfiguration N => Real.exp (Frozen.energy Λ
      (Frozen.bond β (amplitude u η)) (Frozen.site s (amplitude u η)) ω) := by
    refine Continuous.rexp (Continuous.add ?_ ?_)
    · exact continuous_finsetSum _ fun e _ =>
        (continuous_const.mul ((ha _).mul (ha _))).mul continuous_const
    · exact continuous_finsetSum _ fun x _ => (continuous_const.mul (ha x)).mul continuous_const
  simp only [single_eq β s Λ _ hF]
  exact (continuous_finsetSum _ fun b _ => continuous_const.mul (he _)).div
    (continuous_finsetSum _ fun b _ => he _) fun η => (Frozen.partition_pos _ _ _ _).ne'

theorem dependsOn_single (β s : ℝ) (Λ : Finset Site) (u : SpinSpace N) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) : DependsOn (fun η : SpinConfiguration N =>
      ∫ ω, F ω ∂(single β s (some Λ) (amplitude u η)).toMeasure) (neighborhood Λ : Set Site) := by
  intro η ζ h
  have ha {x : Site} (hx : x ∈ neighborhood Λ) : amplitude u η x = amplitude u ζ x := by
    rw [amplitude, h x hx, amplitude]
  have he (ω : Site → Bool) : Frozen.energy Λ (Frozen.bond β (amplitude u η))
      (Frozen.site s (amplitude u η)) ω =
        Frozen.energy Λ (Frozen.bond β (amplitude u ζ)) (Frozen.site s (amplitude u ζ)) ω := by
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e he => ?_)
      (Finset.sum_congr rfl fun x hx => ?_)
    · rw [Frozen.bond, Frozen.bond, ha (endpoints_mem he).1, ha (endpoints_mem he).2]
    · rw [Frozen.site, Frozen.site, ha (subset_neighborhood Λ hx)]
  simp only [single_eq β s Λ _ hF, he, Frozen.partition]

/-- The mean of both colours for a function that also reads the environment. -/
theorem continuous_pair {f : SpinConfiguration N → Tables → ℝ} (hf : ∀ η, Reads A (f η))
    (hc : ∀ p, Continuous fun η => f η p) (Λ : Finset Site) :
    Continuous fun η => ∫ p, f η p ∂pairLaw β s E (some Λ) η := by
  simp only [fun η => (hf η).integral_eq (pairLaw β s E (some Λ) η), Local.real_values]
  exact continuous_finsetSum _ fun c _ => (hc _).mul
    ((continuous_single β s Λ E.p (Local.continuous_matching c.1)).mul
      (continuous_single β s Λ E.q (Local.continuous_matching c.2)))

theorem dependsOn_pair {f : SpinConfiguration N → Tables → ℝ} {S : Set Site}
    (hf : ∀ η, Reads A (f η)) (hd : ∀ p, DependsOn (fun η => f η p) S)
    (hS : (neighborhood Λ : Set Site) ⊆ S) :
    DependsOn (fun η => ∫ p, f η p ∂pairLaw β s E (some Λ) η) S := by
  intro η ζ h
  simp only [fun η => (hf η).integral_eq (pairLaw β s E (some Λ) η), Local.real_values]
  refine Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) (hd _ h) (congrArg₂ (· * ·) ?_ ?_)
  · exact dependsOn_single β s Λ E.p (Local.continuous_matching c.1) fun x hx => h x (hS hx)
  · exact dependsOn_single β s Λ E.q (Local.continuous_matching c.2) fun x hx => h x (hS hx)

theorem continuous_score (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x : Site) (p : Tables) :
    Continuous fun η => Local.score β s E v x η p := by
  have h (u : SpinSpace N) (ω : Site → Bool) :
      Continuous fun η : SpinConfiguration N => Local.tension β s v (amplitude u η) x ω := by
    refine continuous_const.mul (continuous_const.add (continuous_const.mul
      (continuous_finsetSum _ fun y _ => ?_)))
    split_ifs
    exacts [(continuous_amplitude u y).mul continuous_const, continuous_const]
  exact ((continuous_amplitude E.p x).mul (h E.q p.2)).sub
    ((continuous_amplitude E.q x).mul (h E.p p.1))

theorem continuous_paint_fixed (E : Axes N) (p : Tables) :
    Continuous fun η : SpinConfiguration N => paint E p.1 p.2 η := by
  have h : Continuous fun η : SpinConfiguration N => (p.1, p.2, η) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have h1 := (Color.continuous_paint E).comp h
  exact h1

theorem reads_sign (x : Site) (hx : x ∈ A) :
    Reads A fun p : Tables => sign (p.1 x) * sign (p.2 x) := fun p q h => by
  simp only [(h x hx).1, (h x hx).2]

/-- The first term of the slope reads finitely many signs. -/
theorem reads_turn (hD : DependsOn (D x) (B : Set Site)) (η : SpinConfiguration N) :
    Reads (insert x B) fun p : Tables => sign (p.1 x) * sign (p.2 x) * D x (paint E p.1 p.2 η) :=
  (reads_sign x (Finset.mem_insert_self _ _)).map₂
    ((reads_paint hD η).mono (Finset.subset_insert _ _)) (· * ·)

theorem reads_product (hH : DependsOn H (B : Set Site)) (v : Option (Finset Site)) (x : Site)
    (η : SpinConfiguration N) : Reads (B ∪ star x) fun p : Tables =>
      H (paint E p.1 p.2 η) * Local.score β 0 E v x η p :=
  ((reads_paint hH η).mono Finset.subset_union_left).map₂
    ((reads_score β 0 E v x η).mono Finset.subset_union_right) (· * ·)

theorem continuous_boxSlope (cH : Continuous H) (hH : DependsOn H (B : Set Site))
    (cD : Continuous (D x)) (hD : DependsOn (D x) (B : Set Site)) (Λ : Finset Site) :
    Continuous (boxSlope β E H D (some Λ) x) := by
  have h1 (p : Tables) := cH.comp (continuous_paint_fixed E p)
  have h2 (p : Tables) := cD.comp (continuous_paint_fixed E p)
  exact (continuous_pair (reads_turn hD) (fun p => continuous_const.mul (h2 p)) Λ).add
    ((continuous_pair (reads_product hH _ x) (fun p => (h1 p).mul (continuous_score β 0 E _ x p)) Λ).sub
      ((continuous_pair (reads_paint hH) h1 Λ).mul
        (continuous_pair (reads_score β 0 E _ x) (continuous_score β 0 E _ x) Λ)))

/-- The mean over the signs of a region is smooth. -/
theorem isSmooth_box (hβ : 0 ≤ β) (cH : Continuous H) (hH : DependsOn H (B : Set Site))
    (cD : ∀ x, Continuous (D x)) (hB : ∀ x ∉ B, ∀ σ, D x σ = 0)
    (hd : ∀ x σ, HasDerivAt (fun θ => H (swirlAt E x θ σ)) (D x σ) 0) (Λ : Finset Site) :
    IsSmooth E (B ∪ neighborhood Λ) (boxMean β E H (some Λ)) (boxSlope β E H D (some Λ)) where
  dependsOn := by
    refine dependsOn_pair (reads_paint hH) (fun p η ζ h => hH fun x hx => ?_) ?_
    · simp only [paint, h x (Finset.mem_coe.mpr (Finset.mem_union_left _ hx))]
    · exact Finset.coe_subset.mpr Finset.subset_union_right
  continuous := (continuous_pair (reads_paint hH)
    (fun p => cH.comp (continuous_paint_fixed E p)) Λ).continuousOn
  continuous_deriv x :=
    (continuous_boxSlope cH hH (cD x) (dependsOn_deriv hH hB hd x) Λ).continuousOn
  outside x hx η := by
    rw [Finset.notMem_union] at hx
    exact boxSlope_out hB hx.1 hx.2 η
  deriv x _ _ hp hq := hasDerivAt_boxMean hβ hH hd _ hp hq

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope
end

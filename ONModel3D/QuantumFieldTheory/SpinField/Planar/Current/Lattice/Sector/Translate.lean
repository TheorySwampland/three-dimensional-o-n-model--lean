module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Drift

/-!
# The field shift

All words, with any number of bonds, have a translation invariant value.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection renaming turn → recolor
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Functional (Word)
open Moment.Sign (Crossed)
open Scaling.Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η g C : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- Two negative color signs make a reading odd in each color. -/
theorem crossed_of_turn {X : Observable} (h₀ : ∀ σ, X (recolor 0 σ) = -X σ)
    (h₁ : ∀ σ, X (recolor 1 σ) = -X σ) : Crossed X := by
  intro e σ τ h
  have ht : τ = Displacement.Report.Projection.turns e σ := by
    funext x
    apply Subtype.ext
    ext i
    exact (h x i).trans (Displacement.Report.Projection.turns_apply e σ x i).symm
  rw [ht]
  unfold Displacement.Report.Projection.turns
  by_cases e₀ : e 0 <;> by_cases e₁ : e 1 <;> simp [e₀, e₁, h₀, h₁]

theorem color_values (j : Fin 2) (l : Fin m → Base) :
    (∏ i, colorSign j (l i)) = 1 ∨ (∏ i, colorSign j (l i)) = -1 := by
  have h (s : Finset (Fin m)) : (∏ i ∈ s, colorSign j (l i)) = 1 ∨
      (∏ i ∈ s, colorSign j (l i)) = -1 := by
    induction s using Finset.induction_on with
    | empty => exact .inl rfl
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hc : colorSign j (l i) = 1 ∨ colorSign j (l i) = -1 := by
        unfold colorSign
        split
        · split
          · exact .inr rfl
          · exact .inl rfl
        · exact .inr rfl
      rcases hc with hc | hc <;> rcases ih with h | h <;> simp [hc, h]
  exact h Finset.univ

theorem letters_shift (z : Spacing → Spacing) (n : ℕ) (l : Fin m → Base) (y : Fin m → Site)
    (v : Site) : letters z n l (fun i => v + y i) = shift v (letters z n l y) := by
  funext σ
  change (∏ i, slot z n (l i) fun u => σ (v + y i + u)) =
    ∏ i, slot z n (l i) fun u => σ (v + (y i + u))
  simp only [add_assoc]

theorem shift_word {n : ℕ} (l : Fin n → Base) (y : Config 2 n) (x : Point 2) :
    Functional.shift x (Functional.word l y) = Functional.word l fun i => y i + x := by
  unfold Functional.shift Functional.word
  rw [Multiset.map_map]
  rfl

theorem amplitude_inv (he : Extremal ν a b η r h A) (E : ℝ) :
    Tendsto (fun j => E / A j) atTop (𝓝 0) :=
  (tendsto_atTop_mono he.amplitude tendsto_natCast_atTop_atTop).const_div_atTop E

/-- The field shift of the source. -/
theorem Extremal.shift (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (hG : Gains ν g C) (hg : 1 ≤ g) (hC : 0 < C)
    (w : Word) (x : Point 2) (hw : Functional.Separated w) :
    functional ν z a b r h (Functional.shift x w) = functional ν z a b r h w := by
  obtain ⟨n, l, y, rfl⟩ := exists_letters w
  have hy := (Functional.word_separated l y).mp hw
  have hy' : Function.Injective fun i => y i + x := fun i k hik => hy (add_right_cancel hik)
  let u (j : ℕ) (i : Fin n) := cell (mesh (r j)) (y i)
  let v (j : ℕ) := cell (mesh (r j)) x
  have hpos := he.radii.eventually_gt_atTop 0
  have hu : ∀ᶠ j in atTop, ∀ i, ‖real (u j i) - (r j : ℝ) • y i‖ ≤ 1 := by
    filter_upwards [hpos] with j hj i
    exact cell_close hj (y i)
  have hv : ∀ᶠ j in atTop, ∀ i, ‖real (v j + u j i) - (r j : ℝ) • (y i + x)‖ ≤ 2 := by
    filter_upwards [hu, hpos] with j hj hj₀ i
    have h₁ := cell_close hj₀ x
    have h₂ : real (v j + u j i) - (r j : ℝ) • (y i + x) =
        (real (v j) - (r j : ℝ) • x) + (real (u j i) - (r j : ℝ) • y i) := by
      funext k
      simp only [real, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
      ring
    rw [h₂]
    exact (norm_add_le _ _).trans (by linarith only [h₁, hj i])
  have hm : Moves ν z a b r h := he.moves hν hS hl ht hp
  have h₁ := hm l y hy u ((positions_tend he.radii hu).mono_left hyper_top)
  have h₂ := hm l _ hy' (fun j i => v j + u j i)
    ((positions_tend he.radii hv).mono_left hyper_top)
  rw [letters_family] at h₁ h₂
  rw [shift_word]
  have hturn (j : ℕ) (i : Fin 2) (σ : SpinConfiguration 2) :=
    letters_turn z (r j) l (u j) i σ
  have hfix (i : Fin 2) (hi : (∏ k, colorSign i (l k)) = 1) :
      functional ν z a b r h (Functional.word l fun i => y i + x) =
        functional ν z a b r h (Functional.word l y) := by
    have z₁ : functional ν z a b r h (Functional.word l y) = 0 := by
      refine tendsto_nhds_unique h₁ ((tendsto_const_nhds (x := (0 : ℝ))).congr fun j => ?_)
      exact (ratio_fixed hν (X := letters z (r j) l (u j)) i
        (fun σ => by rw [hturn, hi, one_mul]) j).symm
    have z₂ : functional ν z a b r h (Functional.word l fun i => y i + x) = 0 := by
      refine tendsto_nhds_unique h₂ ((tendsto_const_nhds (x := (0 : ℝ))).congr fun j => ?_)
      exact (ratio_fixed hν (X := letters z (r j) l fun i => v j + u j i) i
        (fun σ => by rw [letters_turn, hi, one_mul]) j).symm
    rw [z₁, z₂]
  rcases color_values 0 l with s₀ | s₀
  · exact hfix 0 s₀
  rcases color_values 1 l with s₁ | s₁
  · exact hfix 1 s₁
  have hcr (j : ℕ) : Crossed (letters z (r j) l (u j)) :=
    crossed_of_turn (fun σ => by rw [hturn, s₀, neg_one_mul]) fun σ => by
      rw [hturn, s₁, neg_one_mul]
  obtain ⟨ρ, δ, hρ, hδ, hδ', hs⟩ := cells_spread hy
  obtain ⟨B, hB, hb⟩ := letters_first (ρ := ρ) hν hS hl ht hp n hδ hδ'
  obtain ⟨E, hE, hd⟩ := he.drift (ρ := ρ) hν ht hG hg hC hρ (⌈‖x‖⌉₊ + 1)
  have hdiff : Tendsto (fun j => ratio ν a b r h (fun j => letters z (r j) l fun i => v j + u j i) j -
      ratio ν a b r h (fun j => letters z (r j) l (u j)) j) (hyperfilter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((amplitude_inv he (E * B)).mono_left hyper_top)
    filter_upwards [hyper_le hd, hyper_le (he.radii.eventually hb),
      hyper_le (he.radii.eventually hs), hyper_le hpos, hyper_le (eventually_gt_atTop 0)]
      with j d₁ d₂ d₃ d₄ d₅
    obtain ⟨d₆, d₇⟩ := d₂ l (u j) d₃
    have hvb : v j ∈ box ((⌈‖x‖⌉₊ + 1) * r j) := by
      refine box_real.mpr ((cell_norm d₄ x).trans ?_)
      have e₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ‖x‖) (Nat.cast_nonneg (α := ℝ) (r j))
      have e₂ : (1 : ℝ) ≤ r j := by exact_mod_cast d₄
      push_cast
      linarith only [e₁, e₂]
    have hbd := letters_bounded z (r j) l (u j)
    have hh := d₁ _ hbd d₆ (hcr j) (v j) hvb
    rw [ratio_sub ν a b r h (by exact hbd.translate (v j)) hbd, ← letters_shift] at hh
    refine hh.trans ?_
    have hA : 0 < A j := (by exact_mod_cast d₅ : (0 : ℝ) < j).trans_le (he.amplitude j)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d₇ hE.le) hA.le
  have hlim := hdiff.add h₁
  simp only [sub_add_cancel, zero_add] at hlim
  exact tendsto_nhds_unique h₂ hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end

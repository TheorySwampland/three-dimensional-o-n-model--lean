module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The mean distance of the ratio from one, over the true law of the
spins and letters, is exponentially small in the distance of the
second set of blocks. The constants do not see the block width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Block (tile region index)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L N : ℕ} {P : Sensor A c L} {y : Word A N}
    {T K : Finset Site} {v : Site} {κ : ℝ}

theorem ratio_deviation (hκ : 0 < κ) (hP : Floor P κ) (hv : v ∈ T)
    (hK : ∀ u ∈ K, 1 < ‖u-v‖) (σ : Ω) {z : ℝ}
    (h : ∀ f : Ω → ℝ, Test f 1 → DependsOn f (tile c L v : Set Site) →
      |(∫ τ, f τ ∂(resample P y T σ).toMeasure) - ∫ τ, f τ ∂(resample P y (T \ K) σ).toMeasure| ≤ z) :
    (∫ τ, |ratio P y T K v τ - 1| ∂(resample P y (T \ K) σ).toMeasure) ≤ z := by
  let V := tile c L v
  let q := ratio P y T K v
  let μ := (resample P y (T \ K) σ).toMeasure
  let g (τ : Ω) := q (fillRegion V σ fun i => τ i.val)
  let f (τ : Ω) : ℝ := if 1 ≤ g τ then 1 else -1
  have hq : IsBoundedObservable q := ratio_bounded hκ hP y T K v
  have hg : Measurable g := hq.1.comp ((continuous_fill V σ).measurable.comp
    (Measurable.of_eval fun i => measurable_pi_apply i.val))
  have hf : Test f 1 := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const hg) measurable_const
      measurable_const,fun τ => ?_⟩
    unfold f
    split <;> norm_num
  have hl : DependsOn f (V : Set Site) := by
    intro τ ξ hx
    have he : (fun i : ↥V => τ i.val) = fun i => ξ i.val := funext fun i => hx i.val i.property
    simp only [f,g,he]
  have hgq : ∀ᵐ τ ∂μ, g τ = q τ := by
    filter_upwards [resample_fixed (P := P) (y := y) (V := T \ K) (σ := σ)] with τ ht
    refine ratio_congr fun x hx => ?_
    by_cases hi : x ∈ V
    · simp only [fillRegion,dite_eq_left hi]
    · simp only [fillRegion,dite_eq_right hi]
      refine (ht x fun hm => hx (Finset.mem_erase.mpr ⟨fun he => hi ?_,hm⟩)).symm
      exact Block.mem_tile.mpr he
  have he : (∫ τ, |q τ - 1| ∂μ) = ∫ τ, (f τ * q τ - f τ) ∂μ := by
    refine integral_congr_ae (hgq.mono fun τ ht => ?_)
    dsimp only [f]
    rw [ht]
    split_ifs with h₁
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      ring
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp h₁))]
      ring
  obtain ⟨B,hB⟩ := hq.2
  have hfq : Integrable (fun τ => f τ * q τ) μ := by
    refine Integrable.of_bound (hf.1.mul hq.1).aestronglyMeasurable B (.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.2 τ)).trans (hB τ)
  change (∫ τ, |q τ - 1| ∂μ) ≤ z
  rw [he,integral_sub hfq (hf.integrable μ),← resample_ratio hκ hP hv hK hf hl σ]
  exact (le_abs_self _).trans (h f hf hl)

variable {ν : ProbabilityMeasure Ω}

/-- The mean over the true law. The blocks T without K are drawn again, all others are known. -/
theorem ratio_mean (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {o : Site} {L N : ℕ} {P : Sensor A o L} {ρ : Measure (Word A N)} [IsProbabilityMeasure ρ]
      {κ : ℝ}, 0 < κ → Floor P κ → P.Records ν ρ → ∀ {v : Site} {n : ℕ}, 16 ≤ n →
      P.Small N (move v (domain n)) δ → ∀ T K : Finset Site, v ∈ T →
      (∀ u ∈ K, u ∉ move v (domain n)) → (∫ p, |ratio P p.1 T K v p.2 - 1| ∂ρ ⊗ₘ P.posterior ν N) ≤
        C * (1+(n:ℝ))^2 * Real.exp (-(c*n)) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := resample_separation hν ht
  refine ⟨δ,2*C,c,hδ,mul_pos two_pos hC,hc,?_⟩
  intro A _ _ _ o L N P ρ _ κ hκ hP hr v n hn hs T K hv hK
  have hfar : ∀ u ∈ K, 1 < ‖u-v‖ := by
    intro u hu
    by_contra hd
    refine hK u hu ?_
    change u ∈ move v (box (n-4))
    rw [Block.mem_move_box]
    refine (not_lt.mp hd).trans ?_
    exact_mod_cast (show 1 ≤ n-4 by omega)
  have hvK : v ∈ T \ K := Finset.mem_sdiff.mpr ⟨hv,fun h => by
    have := hfar v h
    rw [sub_self,norm_zero] at this
    linarith only [this]⟩
  have hsame : move v (domain n) ∩ (T \ K) = move v (domain n) ∩ T := by
    ext u
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun hu => hK u hu h.1⟩⟩
  obtain ⟨Z₁,⟨B₁,hB₁⟩,_,hm₁,hz₁⟩ := h hr hn hs T hv
  obtain ⟨Z₂,⟨B₂,hB₂⟩,_,hm₂,hz₂⟩ := h hr hn hs (T \ K) hvK
  let μ := ρ ⊗ₘ P.posterior ν N
  let F (p : Word A N × Ω) := |ratio P p.1 T K v p.2 - 1|
  have hpoint (y : Word A N) (σ : Ω) :
      (∫ τ, F (y,τ) ∂(resample P y (T \ K) σ).toMeasure) ≤ Z₁ (y,σ) + Z₂ (y,σ) := by
    refine ratio_deviation hκ hP hv hfar σ fun f hf hl => ?_
    have h₁ := hz₁ y σ f hf hl
    have h₂ := hz₂ y σ f hf hl
    rw [hsame] at h₂
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have hF (y : Word A N) : ∃ B, Test (fun σ => F (y,σ)) B := by
    obtain ⟨hm,B,hB⟩ := ratio_bounded hκ hP y T K v
    refine ⟨B+1,((hm.sub measurable_const).abs),fun σ => ?_⟩
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hB σ) (by norm_num))
  choose B hB using hF
  have hFt : Test F (∑ y, |B y|) := by
    refine ⟨measurable_from_prod_countable_right fun y => (hB y).1,fun p => ?_⟩
    exact ((hB p.1).2 p.2).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun y => |B y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p.1)))
  have hstay : (∫ p, F p ∂μ) =
      ∫ p, ∫ τ, F (p.1,τ) ∂(resample P p.1 (T \ K) p.2).toMeasure ∂μ := by
    have hG : Test (fun p : Word A N × Ω => ∫ τ, F (p.1,τ) ∂(resample P p.1 (T \ K) p.2).toMeasure)
        (∑ y, |B y|) :=
      ⟨measurable_from_prod_countable_right fun y => (resample_test (hB y)).1,
        fun p => (hFt.comp measurable_prodMk_left).mean _⟩
    rw [Measure.integral_compProd (hFt.integrable _),Measure.integral_compProd (hG.integrable _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact (Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code y) 0
      (free_isGibbs hν) _ (hB y)).symm
  change (∫ p, F p ∂μ) ≤ _
  rw [hstay]
  refine (integral_mono_of_nonneg (.of_forall fun p => integral_nonneg fun τ => abs_nonneg _)
    ((hB₁.integrable μ).add (hB₂.integrable μ)) (.of_forall fun p => hpoint p.1 p.2)).trans ?_
  change (∫ p, (Z₁ p + Z₂ p) ∂μ) ≤ _
  rw [integral_add (hB₁.integrable μ) (hB₂.integrable μ)]
  exact (add_le_add hm₁ hm₂).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

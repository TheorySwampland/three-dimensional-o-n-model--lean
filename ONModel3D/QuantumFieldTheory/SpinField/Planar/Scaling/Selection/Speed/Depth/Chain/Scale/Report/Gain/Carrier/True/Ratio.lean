module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The law of one block when a second set of blocks is drawn again,
divided by its law when the true spins of the second set are kept, is
a ratio of four Gibbs integrals. Its distance from one is the change
of the law of the block. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed (gibbsAverage IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor Word)
open Block (tile region index)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L N : ℕ}

/-- The Gibbs integral of the letter weights over the spins of the blocks T. -/
@[expose] def part (P : Sensor A c L) (y : Word A N) (T : Finset Site) (σ : Ω) : ℝ :=
  total (region c L T) (P.weight y) σ

variable {P : Sensor A c L} {y : Word A N} {T K : Finset Site} {v : Site} {σ τ : Ω}

theorem weight_bounded (P : Sensor A c L) (y : Word A N) : IsBoundedObservable (P.weight y) :=
  ⟨(P.weight_test y).1,1,(P.weight_test y).2⟩

theorem part_pos (P : Sensor A c L) (y : Word A N) (T : Finset Site) (σ : Ω) : 0 < part P y T σ :=
  total_pos (weight_bounded P y) (P.weight_pos y) _ _

theorem part_congr (h : ∀ x, index c L x ∉ T → σ x = τ x) : part P y T σ = part P y T τ :=
  total_congr (fun x hx => h x (mt Block.mem_region.mpr hx)) _

theorem measurable_part (P : Sensor A c L) (y : Word A N) (T : Finset Site) :
    Measurable (part P y T) := measurable_total (weight_bounded P y) _

theorem resample_mean {f : Ω → ℝ} (hf : Measurable f) (T : Finset Site) (σ : Ω) :
    (∫ τ, f τ ∂(resample P y T σ).toMeasure) =
      total (region c L T) (fun τ => f τ * P.weight y τ) σ / part P y T σ := by
  have hw := weight_bounded P y
  have h1 := total_pos (F := fun _ => (1:ℝ)) ⟨measurable_const,1,fun _ => by norm_num⟩
    (fun _ => one_pos) (region c L T) σ
  refine (Stress.Fixed.Construction.Posterior.conditioned.integral _ (P.measurable_code y) 0
    (region c L T) σ f).trans ?_
  have hL : Stress.Fixed.Construction.Posterior.likelihood (P.code y) 0 = P.weight y :=
    funext (P.likelihood y)
  have hm : Measurable fun τ => f τ * P.weight y τ := hf.mul hw.1
  rw [hL,total_average hm,total_average hw.1,part,div_div_div_cancel_right₀ h1.ne']

/-- One positive lower bound for all letter probabilities. -/
@[expose] def Floor (P : Sensor A c L) (κ : ℝ) : Prop := ∀ σ i a, κ ≤ (P.read σ i).mass a

theorem part_bounds {κ : ℝ} (hκ : 0 < κ) (hP : Floor P κ) (y : Word A N) (T : Finset Site) :
    ∃ a > (0:ℝ), ∃ b : ℝ, ∀ σ, a ≤ part P y T σ ∧ part P y T σ ≤ b := by
  let B := region c L T
  let C := betaChi * (incidentBonds B).card
  have hr : IsProbabilityMeasure (reference 2 B) := by unfold reference; infer_instance
  have hβ : 0 ≤ betaChi := NonGaussian.Threshold.betaChi_pos.le
  have hE (σ : Ω) (η : Pattern 2 B) : |betaChi * ∑ e ∈ incidentBonds B,
      inner ℝ (fillRegion B σ η e.1).val (fillRegion B σ η (e.1 + Pi.single e.2 1)).val| ≤ C := by
    rw [abs_mul,abs_of_nonneg hβ]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans ?_) hβ
    refine (Finset.sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans_eq (by rw [nsmul_eq_mul,mul_one])
    refine (abs_real_inner_le_norm ..).trans_eq ?_
    rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,mul_one]
  have hw (σ : Ω) (η : Pattern 2 B) : Real.exp (-C) ≤ weight betaChi B (fun x => (σ x).val) η ∧
      weight betaChi B (fun x => (σ x).val) η ≤ Real.exp C := by
    rw [weight_fill]
    have h := abs_le.mp (hE σ η)
    exact ⟨Real.exp_le_exp.mpr h.1,Real.exp_le_exp.mpr h.2⟩
  have hW (σ : Ω) : κ^(Fintype.card ↥(box N)) ≤ P.weight y σ := by
    change _ ≤ ∏ i : ↥(box N), (P.read σ i.val).mass (y i)
    rw [← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hκ.le) fun i _ => hP σ i.val (y i)
  let u := κ^(Fintype.card ↥(box N))
  have hu : 0 < u := pow_pos hκ _
  refine ⟨u * Real.exp (-C),mul_pos hu (Real.exp_pos _),1 * Real.exp C,fun σ => ?_⟩
  have hi := integrable_total (weight_bounded P y) B σ
  have hc (a : ℝ) : (∫ _ : Pattern 2 B, a ∂reference 2 B) = a := by
    rw [integral_const,probReal_univ,one_smul]
  constructor
  · rw [← hc (u * _)]
    exact integral_mono (integrable_const _) hi fun η =>
      mul_le_mul (hW _) (hw σ η).1 (Real.exp_pos _).le (P.weight_pos ..).le
  · rw [← hc (1 * _)]
    exact integral_mono hi (integrable_const _) fun η =>
      mul_le_mul ((P.array N _).le_one y) (hw σ η).2 (Real.exp_pos _).le zero_le_one

/-- The four integrals of the block v against the blocks K. -/
@[expose] def ratio (P : Sensor A c L) (y : Word A N) (T K : Finset Site) (v : Site) (σ : Ω) : ℝ :=
  part P y (T.erase v) σ * part P y (T \ K) σ /
    (part P y T σ * part P y ((T \ K).erase v) σ)

theorem ratio_pos (P : Sensor A c L) (y : Word A N) (T K : Finset Site) (v : Site) (σ : Ω) :
    0 < ratio P y T K v σ := by
  unfold ratio
  have h (S : Finset Site) := part_pos P y S σ
  exact div_pos (mul_pos (h _) (h _)) (mul_pos (h _) (h _))

theorem ratio_congr (h : ∀ x, index c L x ∉ (T \ K).erase v → σ x = τ x) :
    ratio P y T K v σ = ratio P y T K v τ := by
  have hs {S : Finset Site} (hS : (T \ K).erase v ⊆ S) : part P y S σ = part P y S τ :=
    part_congr fun x hx => h x fun hi => hx (hS hi)
  have h₁ : (T \ K).erase v ⊆ T.erase v := Finset.erase_subset_erase _ Finset.sdiff_subset
  rw [ratio,ratio,hs h₁,hs (Finset.erase_subset _ _),hs ((Finset.erase_subset _ _).trans
    Finset.sdiff_subset),hs le_rfl]

theorem measurable_ratio (P : Sensor A c L) (y : Word A N) (T K : Finset Site) (v : Site) :
    Measurable (ratio P y T K v) :=
  ((measurable_part P y _).mul (measurable_part P y _)).div
    ((measurable_part P y _).mul (measurable_part P y _))

private theorem region_split (hv : v ∈ T) : tile c L v ∪ region c L (T.erase v) = region c L T := by
  ext x
  simp only [Finset.mem_union,Block.mem_tile,Block.mem_region,Finset.mem_erase]
  constructor
  · rintro (h | h)
    · exact h ▸ hv
    · exact h.2
  · intro h
    by_cases he : index c L x = v
    · exact .inl he
    · exact .inr ⟨he,h⟩

private theorem region_away : Disjoint (tile c L v) (region c L (T.erase v)) :=
  Finset.disjoint_left.mpr fun _ hx h =>
    (Finset.mem_erase.mp (Block.mem_region.mp h)).1 (Block.mem_tile.mp hx)

theorem ratio_bounded {κ : ℝ} (hκ : 0 < κ) (hP : Floor P κ) (y : Word A N) (T K : Finset Site)
    (v : Site) : IsBoundedObservable (ratio P y T K v) := by
  obtain ⟨a₁,_,b₁,h₁⟩ := part_bounds hκ hP y (T.erase v)
  obtain ⟨a₂,_,b₂,h₂⟩ := part_bounds hκ hP y (T \ K)
  obtain ⟨a₃,ha₃,_,h₃⟩ := part_bounds hκ hP y T
  obtain ⟨a₄,ha₄,_,h₄⟩ := part_bounds hκ hP y ((T \ K).erase v)
  refine ⟨measurable_ratio P y T K v,b₁*b₂/(a₃*a₄),fun σ => ?_⟩
  rw [abs_of_pos (ratio_pos ..)]
  have hb : 0 ≤ b₁ := (part_pos P y _ σ).le.trans (h₁ σ).2
  exact div_le_div₀ (mul_nonneg hb ((part_pos P y _ σ).le.trans (h₂ σ).2))
    (mul_le_mul (h₁ σ).2 (h₂ σ).2 (part_pos ..).le hb) (mul_pos ha₃ ha₄)
    (mul_le_mul (h₃ σ).1 (h₄ σ).1 ha₄.le (part_pos ..).le)

/-- Resampling K as well tilts the law of the block v by the ratio. -/
theorem resample_ratio {κ : ℝ} (hκ : 0 < κ) (hP : Floor P κ) (hv : v ∈ T)
    (hK : ∀ u ∈ K, 1 < ‖u-v‖) {f : Ω → ℝ} {B : ℝ} (hf : Test f B)
    (hl : DependsOn f (tile c L v : Set Site)) (σ : Ω) :
    (∫ τ, f τ ∂(resample P y T σ).toMeasure) =
      ∫ τ, f τ * ratio P y T K v τ ∂(resample P y (T \ K) σ).toMeasure := by
  let V := tile c L v
  let D := region c L (T.erase v)
  let D' := region c L ((T \ K).erase v)
  have hvK : v ∈ T \ K := Finset.mem_sdiff.mpr ⟨hv,fun h => by
    have := hK v h
    rw [sub_self,norm_zero] at this
    linarith only [this]⟩
  have hq := ratio_bounded hκ hP y T K v
  have hw := weight_bounded P y
  have hfb : IsBoundedObservable f := ⟨hf.1,B,hf.2⟩
  have hin {ξ : Pattern 2 V} {x : Site} (hx : index c L x ∉ T) : fillRegion V σ ξ x = σ x := by
    have : x ∉ V := fun h => hx ((Block.mem_tile.mp h).symm ▸ hv)
    simp only [fillRegion,dite_eq_right this]
  have hin' {ξ : Pattern 2 V} {x : Site} (hx : index c L x ∉ T \ K) : fillRegion V σ ξ x = σ x := by
    have : x ∉ V := fun h => hx ((Block.mem_tile.mp h).symm ▸ hvK)
    simp only [fillRegion,dite_eq_right this]
  have hf' {R : Finset Site} (hR : Disjoint V R) (σ τ : Ω) (h : ∀ x ∉ R, σ x = τ x) : f σ = f τ :=
    hl fun x hx => h x (Finset.disjoint_left.mp hR hx)
  have hrim : ∀ τ, rimWeight V D τ = rimWeight V D' τ := by
    refine rimWeight_congr (Block.region_mono (Finset.erase_subset_erase _ Finset.sdiff_subset))
      ?_ region_away
    have far {x z : Site} (hx : x ∈ V) (hz : z ∈ D \ D') (hd : ‖x-z‖ ≤ 1) : False := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hz
      have hT := Finset.mem_erase.mp (Block.mem_region.mp h₁)
      have hu : index c L z ∈ K := by
        by_contra h
        exact h₂ (Block.mem_region.mpr (Finset.mem_erase.mpr
          ⟨hT.1,Finset.mem_sdiff.mpr ⟨hT.2,h⟩⟩))
      have hw : (1:ℝ) ≤ Block.width L := by exact_mod_cast Block.width_pos L
      have hn := Block.tile_near hx (Block.index_mem c L z) (hd.trans hw)
      rw [norm_sub_rev] at hn
      exact (hK _ hu).not_ge hn
    have hone (e : Site × Fin 3) : ‖e.1 - target e‖ ≤ 1 := by
      rw [target,sub_add_cancel_left,norm_neg]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      by_cases hj : j = e.2
      · rw [hj,Pi.single_eq_same,norm_one]
      · rw [Pi.single_eq_of_ne hj,norm_zero]
        exact zero_le_one
    rintro e (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact far h₁ h₂ (hone e)
    · exact far h₁ h₂ ((norm_sub_rev _ _).trans_le (hone e))
  have h₁ : total (region c L T) (fun τ => f τ * P.weight y τ) σ =
      ∫ ξ, rimWeight V D (fillRegion V σ ξ) * (f (fillRegion V σ ξ) *
        part P y (T.erase v) (fillRegion V σ ξ)) ∂reference 2 V := by
    rw [← region_split hv,total_union region_away (hfb.mul hw)]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only
    rw [total_pull (hf' region_away)]
    rfl
  have h₂ : total (region c L (T \ K)) (fun τ => f τ * ratio P y T K v τ * P.weight y τ) σ =
      ∫ ξ, rimWeight V D' (fillRegion V σ ξ) * (f (fillRegion V σ ξ) *
        ratio P y T K v (fillRegion V σ ξ) *
          part P y ((T \ K).erase v) (fillRegion V σ ξ)) ∂reference 2 V := by
    rw [← region_split hvK,total_union region_away ((hfb.mul hq).mul hw)]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only
    rw [total_pull (G := fun τ => f τ * ratio P y T K v τ) fun σ τ h =>
      congrArg₂ (· * ·) (hf' region_away σ τ h)
        (ratio_congr fun x hx => h x (mt Block.mem_region.mp hx))]
    rfl
  rw [resample_mean hf.1,resample_mean (f := fun τ => f τ * ratio P y T K v τ) (hf.1.mul hq.1),h₁,h₂,div_eq_div_iff
    (part_pos ..).ne' (part_pos ..).ne',← integral_mul_const,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  have h₃ : part P y T (fillRegion V σ ξ) = part P y T σ := part_congr fun x hx => hin hx
  have h₄ : part P y (T \ K) (fillRegion V σ ξ) = part P y (T \ K) σ :=
    part_congr fun x hx => hin' hx
  have h₅ := (part_pos P y T σ).ne'
  have h₆ := (part_pos P y ((T \ K).erase v) (fillRegion V σ ξ)).ne'
  rw [hrim,ratio,h₃,h₄]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end

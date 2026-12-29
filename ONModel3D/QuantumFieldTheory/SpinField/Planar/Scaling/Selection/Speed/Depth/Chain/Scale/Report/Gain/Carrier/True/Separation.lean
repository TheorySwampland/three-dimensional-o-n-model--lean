module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Resample a set of blocks, or only its part near one of them. The
law of that one block changes by an exponentially small amount in the
mean, whatever set of blocks keeps its true spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (Animal.Rooted)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Probe
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain rim depth guard rate rate_pos prefactor prefactor_pos long)
open Recovery.Letter (Sensor Word)
open Block (tile region index)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- True spins on D, current spins elsewhere. -/
def overwrite (c : Site) (L : ℕ) (D : Finset Site) (η σ : Ω) : Ω :=
  fun x => if index c L x ∈ D then η x else σ x

theorem overwrite_eq {c : Site} {L : ℕ} {D : Finset Site} {η σ : Ω}
    (h : ∀ x, index c L x ∈ D → σ x = η x) : overwrite c L D η σ = σ := by
  funext x
  by_cases hx : index c L x ∈ D
  · exact (ite_eq_left hx).trans (h x hx).symm
  · exact ite_eq_right hx

theorem overwrites (c : Site) (L : ℕ) {V : Finset Site} (P : World Ω V)
    (hP : P.toBlocks = Block.spins c L) (D : Finset Site) (η : Ω) :
    Overwrites P D (overwrite c L D η) := by
  have ha (u : Site) (x y : Ω) : P.agree u x y ↔ ∀ i ∈ tile c L u, x i = y i := by
    rw [hP]
    rfl
  refine ⟨Measurable.of_eval fun x => ?_,fun x u hu => (ha ..).mpr fun i hi => ?_,
    fun x y u hu => (ha ..).mpr fun i hi => ?_⟩
  · by_cases hx : index c L x ∈ D
    · simpa only [overwrite,ite_eq_left hx] using measurable_const
    · simpa only [overwrite,ite_eq_right hx] using measurable_pi_apply x
  · exact ite_eq_right ((Block.mem_tile.mp hi).symm ▸ hu)
  · have hd : index c L i ∈ D := (Block.mem_tile.mp hi).symm ▸ hu
    exact (ite_eq_left hd).trans (ite_eq_left hd).symm

variable {A : Type} [Fintype A] {c : Site} {L N : ℕ}

/-- The spins of the blocks of V drawn again, given the letters y and all other spins. -/
def resample (P : Sensor A c L) (y : Word A N) (V : Finset Site) (σ : Ω) : ProbabilityMeasure Ω :=
  Block.conditional c L (P.code y) (P.measurable_code y) 0 V σ

variable {P : Sensor A c L} {y : Word A N} {V U : Finset Site} {σ : Ω}

theorem resample_fixed : ∀ᵐ τ ∂(resample P y V σ).toMeasure, ∀ x, index c L x ∉ V → τ x = σ x :=
  (Stress.Fixed.Construction.Posterior.conditioned.fixed _ (P.measurable_code y) _ _ _).mono
    fun _ h x hx => h x (mt Block.mem_region.mp hx)

theorem resample_congr {τ : Ω} (h : ∀ x, index c L x ∉ V → σ x = τ x) :
    resample P y V σ = resample P y V τ :=
  Stress.Fixed.Construction.Posterior.conditioned_congr _ (P.measurable_code y) _
    fun x hx => h x (mt Block.mem_region.mpr hx)

theorem resample_tower (h : U ⊆ V) {f : Ω → ℝ} {B : ℝ} (hf : Test f B) :
    (∫ τ, ∫ ξ, f ξ ∂(resample P y U τ).toMeasure ∂(resample P y V σ).toMeasure) =
      ∫ τ, f τ ∂(resample P y V σ).toMeasure :=
  Stress.Fixed.Construction.Posterior.conditioned.tower _ (P.measurable_code y) _ (Block.region_mono h) σ hf

theorem resample_test {f : Ω → ℝ} {B : ℝ} (hf : Test f B) :
    Test (fun σ => ∫ τ, f τ ∂(resample P y V σ).toMeasure) B :=
  Stress.Fixed.Construction.Posterior.conditioned.test _ (P.measurable_code y) _ _ hf

theorem world_law (P : Sensor A c L) (y : Word A N) (V U : Finset Site) (σ : Ω) :
    (P.world V y).law U σ = resample P y U σ := rfl

theorem world_score_zero (P : Sensor A c L) (y : Word A N) {i : Site} (hi : i ∉ V) (σ : Ω) :
    (P.world V y).score i σ = 0 := by
  simp [Sensor.world,Block.world,Sensor.rate,Block.score,Block.costAt,hi]

/-- One comparison with a reserve W for the scores near the block v. -/
theorem resample_compare {O : Finset Site} {k : ℕ} {v : Site} {T : Finset Site}
    (hg : Guard U O {v} k) (hv : v ∈ T) {W : Ω → ℝ} {B : ℝ} (hW : Test W B)
    (hp : ∀ z, 0 ≤ W z) (hc : ∀ o ∈ O, ∀ S : Finset Site, S.card ≤ k → Animal.Rooted o S →
      ∀ z, Real.exp (2 * ∑ i ∈ S, if i ∈ U then P.localError i y z else 0) ≤ W z)
    {f : Ω → ℝ} (hf : Test f 1) (hl : DependsOn f (tile c L v : Set Site)) :
    |(∫ τ, f τ ∂(resample P y (U ∩ T) σ).toMeasure) - ∫ τ, f τ ∂(resample P y T σ).toMeasure| ≤
      2 * Real.exp (-(decay*k)) * (O.card * Real.exp charge +
        (∫ τ, W τ ∂(resample P y (U ∩ T) σ).toMeasure) +
          ∫ τ, W τ ∂(resample P y T σ).toMeasure) := by
  let X := P.world (U ∩ T) y
  let D := U \ T
  have hu : U \ D = U ∩ T := by
    ext i
    simp only [D,Finset.mem_sdiff,Finset.mem_inter,not_and_not_right]
    exact ⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩
  let o := overwrite c L D σ
  have ho : Overwrites X D o := overwrites c L X rfl D σ
  let Y := pinned X ho hu.le
  have hY (x : Ω) (g : Ω → ℝ) : Y.mean U x g = ∫ τ, g τ ∂(resample P y (U ∩ T) (o x)).toMeasure := by
    change (∫ τ, g τ ∂(X.law (U \ D) (o x)).toMeasure) = _
    rw [hu,world_law]
  have hD (u : Site) (h : u ∈ D) : u ∉ T := (Finset.mem_sdiff.mp h).2
  have fix {x : Ω} (hx : ∀ i, index c L i ∉ T → x i = σ i) : o x = x :=
    overwrite_eq fun i hi => hx i (hD _ hi)
  let w (z : Ω) := W (o z)
  have hw : Test w B := hW.comp ho.measurable
  have hcov : Covers Y O k w := by
    intro a ha S hS hr z
    refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ zero_le_two))
      (hc a ha S hS hr (o z))
    refine Finset.sum_le_sum fun i _ => ?_
    change (if i ∈ D then 0 else X.score i (o z)) ≤ _
    by_cases hi : i ∈ D
    · rw [ite_eq_left hi]
      split
      · exact (P.localError_mem ..).1
      · exact le_rfl
    · rw [ite_eq_right hi]
      by_cases hU : i ∈ U
      · have hT : i ∈ U ∩ T := by
          rw [← hu]
          exact Finset.mem_sdiff.mpr ⟨hU,hi⟩
        rw [ite_eq_left hU,P.world_score hT]
      · rw [ite_eq_right hU]
        have hT : i ∉ U ∩ T := fun h => hU (Finset.mem_inter.mp h).1
        exact (world_score_zero P y hT _).le
  have hvU : v ∈ U := hg.inside (Finset.mem_singleton_self v)
  have huse : Y.toBlocks.uses {v} f := by
    intro x z h
    refine hl fun i hi => ?_
    rcases h v (Finset.mem_singleton_self v) with h | h
    · exact ((hD v h) hv).elim
    · exact h i hi
  have key (x z : Ω) := hg.compare Y hw (fun z => hp _) hcov x z hf huse
  have mean_w {x : Ω} (hx : ∀ i, index c L i ∉ T → x i = σ i) :
      Y.mean U x w = ∫ τ, W τ ∂(resample P y (U ∩ T) x).toMeasure := by
    rw [hY,fix hx]
    refine integral_congr_ae (resample_fixed.mono fun τ ht => congrArg W ?_)
    refine overwrite_eq fun i hi => ?_
    rw [ht i fun h => hD _ hi (Finset.mem_inter.mp h).2]
    exact hx i (hD _ hi)
  have hσ (i : Site) (_ : index c L i ∉ T) : σ i = σ i := rfl
  let F (x : Ω) := ∫ τ, f τ ∂(resample P y (U ∩ T) x).toMeasure
  let G (x : Ω) := ∫ τ, W τ ∂(resample P y (U ∩ T) x).toMeasure
  let e := 2 * Real.exp (-(decay*k))
  have he : 0 ≤ e := by positivity
  have near {x : Ω} (hx : ∀ i, index c L i ∉ T → x i = σ i) :
      |F σ - F x| ≤ e * (O.card * Real.exp charge + G σ + G x) := by
    have h₁ := key σ x
    have h₂ := key x σ
    rw [hY,hY,fix hσ,fix hx,mean_w hσ,mean_w hx] at h₁ h₂
    refine abs_le.mpr ⟨?_,h₁⟩
    have hs : e * (O.card * Real.exp charge + G x + G σ) =
        e * (O.card * Real.exp charge + G σ + G x) := by ring
    linarith only [h₂,hs]
  have ht : Test F 1 := resample_test hf
  have hG : Test G B := resample_test hW
  let μ := (resample P y T σ).toMeasure
  have h₁ : (∫ τ, f τ ∂μ) = ∫ τ, F τ ∂μ :=
    (resample_tower Finset.inter_subset_right hf).symm
  have h₂ : (∫ τ, W τ ∂μ) = ∫ τ, G τ ∂μ :=
    (resample_tower Finset.inter_subset_right hW).symm
  change |F σ - ∫ τ, f τ ∂μ| ≤ e * (O.card * Real.exp charge + G σ + ∫ τ, W τ ∂μ)
  rw [h₁,h₂]
  have hs : F σ - (∫ τ, F τ ∂μ) = ∫ τ, (F σ - F τ) ∂μ := by
    rw [integral_sub (integrable_const _) (ht.integrable μ),integral_const,probReal_univ,one_smul]
  have hr : (∫ τ, e * (O.card * Real.exp charge + G σ + G τ) ∂μ) =
      e * (O.card * Real.exp charge + G σ + ∫ τ, G τ ∂μ) := by
    rw [integral_const_mul,integral_add (integrable_const _) (hG.integrable μ),integral_const,
      probReal_univ,one_smul]
  rw [hs,← hr]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae
    ((integrable_const _).sub (ht.integrable μ)).abs
    (((integrable_const _).add (hG.integrable μ)).const_mul e) ?_)
  exact resample_fixed.mono fun τ hτ => near hτ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end

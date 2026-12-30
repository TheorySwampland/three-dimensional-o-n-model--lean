module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Total
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The limit of the word law on windows. For every report network which
moves words, the defect of the law at the scaling law is bounded by a
positive power of the width of the tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Response.Probe (profile)
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External.Shell (drift)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity probe continuous_probe)
open Selection.Observation.Estimate.Ward.Detector (point)
open Law (measured Local)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {m : ℕ}

/-- The defect of the word law on windows, for a tensor with real pairings. -/
def windowDefect (μ : FieldLaw 2) (l : Fin m → Fin 2) (f : Fin m → RealTest) (v : Fin m → Point 2)
    (P : Potential) (T : Point 2 → Fin 3 → Fin 3 → Stress.Shear.Net.Space μ) : ℝ :=
  work P (fun x i j => ∫ ω, T x i j ω * product₀ l f ω ∂μ.toMeasure) +
    ∑ k, ∫ ω, product₀ l (derived f v k) ω ∂μ.toMeasure

private theorem unit_change (z₁ z₂ : Spacing → Spacing) (b : Spacing) (l : Fin m → Fin 2)
    (g : Fin m → RealTest) (σ : SpinConfiguration 2) :
    product S z₂ b l g σ = ((z₂ b).val / (z₁ b).val)^m * product S z₁ b l g σ := by
  have h (c : Fin 2) (g : RealTest) :
      field S z₂ b c σ g = (z₂ b).val / (z₁ b).val * field S z₁ b c σ g := by
    change (z₂ b).val * S b σ (componentTest c g) = _ * ((z₁ b).val * S b σ (componentTest c g))
    rw [← mul_assoc,div_mul_cancel₀ _ (z₁ b).property.ne']
  simp only [product,h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem drift_sum (hS : IsRawField S) {n : ℕ} (z : Spacing → Spacing)
    (h : ℝ) {F : Fin m → RealTest} (hF : ∀ i, HasCompactSupport ⇑(F i)) (l : Fin m → Fin 2)
    (v : Fin m → Point 2) :
    ∑ x ∈ places (mesh n) hF, weigh (mesh n) F x * drift ν z n h (point (mesh n) ∘ x) v l =
      -∑ k, ∫ σ, product S z (mesh n) l (smoothed (mesh n) h hF v k) σ ∂ν.toMeasure := by
  have hi (x : Fin m → Site) (k : Fin m) :
      Integrable (External.variation z (mesh n) h (point (mesh n) ∘ x) l v k) ν.toMeasure := by
    refine (memLp_continuous (ν := ν) ?_).integrable (by norm_num)
    exact (continuous_finsetSum _ fun d _ => (External.continuous_moving z (mesh n) h _ (0,d) (l k)).const_smul (v k d)).mul
      (continuous_finsetProd _ fun i _ => External.continuous_signal z (mesh n) h _ (l i))
  simp only [drift,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← driven_product h (mesh n) hF l v k,← integral_neg]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ => (hi x k).const_mul _]
  exact integral_congr_ae (.of_forall fun σ => variation_sum hF hS h l v k σ)

variable {n : ℕ → ℕ} {μ : FieldLaw 2}
    {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {α κ A : ℝ} {z : Spacing → Spacing}

/-- The word law for one steady configuration of windows. -/
theorem tested (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hg : 4 ≤ (k:ℝ)) (hp : Parameters α κ) (hA : 1 < A) (hM : Moves hν W Y k α κ A)
    (hn : Tendsto n atTop atTop)
    (hl : HasFieldLimit atTop (fun u => law ν S z (mesh (n u))) μ)
    (hz : ∃ C : ℝ, ∀ᶠ u in atTop, (z (mesh (n u))).val ≤
      C * (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (n u))).val)
    (l : Fin m → Fin 2) {f : Fin m → RealTest} {v : Fin m → Point 2} {P : Potential} (hf : Steady f v P) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (a : Spacing)
      (T : Point 2 → Fin 3 → Fin 3 → Stress.Shear.Net.Space μ), a.val = ε →
        Reads ν S z μ n W Y k a (depth A ε) T → |windowDefect μ l f v P T| ≤ B * ε^δ := by
  obtain ⟨r,D,hroom⟩ := hf.room
  obtain ⟨K,hK,hb⟩ := smooth_bound P
  have hr₀ := hroom.radius
  have hD₀ := hroom.size
  obtain ⟨δ,B,hδ,hB,he⟩ := hM m (ρ := min 1 (r/24)) (d := D+2) (by positivity) (min_le_left _ _)
    (by positivity) hK
  obtain ⟨C,hC⟩ := hz
  have hvan : Vanishing fun u => mesh (n u) := Response.mesh_vanishing.comp hn
  obtain ⟨E,hE,hweight⟩ := weight_bound hvan hf.compact
  let C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right ..)
  refine ⟨δ,C'^m * (E * B),hδ,by positivity,?_⟩
  filter_upwards [he,bare_local (W := W) (Y := Y) hν hg (zero_le_one.trans hA.le) one_pos,
    Response.Coarse.depth_large (zero_le_one.trans hA.le),self_mem_nhdsWithin] with ε he hloc hM₁ hε a T ha hT
  have hε₀ : 0 < ε := hε
  subst ha
  let z₁ := varianceUnit ν (Threshold.twoPoint_nonneg hν)
  let h := fun u => reportScale α κ (n u)
  have hh : ∀ u, 0 < h u := fun u => reportScale_pos ..
  have hh₁ : Tendsto h atTop (𝓝 0) := (reportScale_bound hp.alpha hp.kappa).tendsto_zero.comp hn
  have hh₂ : Tendsto (fun u => (mesh (n u)).val / h u) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (hp.length.comp hn)).congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with u hu
    rw [mesh_val hu,Function.comp_apply,Function.comp_apply,mul_inv,div_eq_mul_inv]
  let g := fun u i => blur (mesh (n u)) (f i) (hf.compact i) (profile (mesh (n u)) (h u))
  have hg₁ (i : Fin m) := profile_motion (hf.compact i) hh hh₁ hvan
  have hP : ∀ i, HasCompactSupport ⇑(velocity P i) :=
    Selection.Observation.Estimate.Discrete.Common.Stokes.velocity_compact hf.stream
  have hlim₁ := measured_limit W Y k l (g := g) hν hS hn hl hT hg hM₁ hg₁ hP
    (R := fun u => roots f r D (n u)) (by
      filter_upwards [hn.eventually (eventually_gt_atTop 0)] with u hu a ha i j
      exact hroom.inactive hu ha i j)
  have hlim₂ := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ =>
    moving (h := fun y => ∏ i, y i) l hν hS hl
      (fun j => smoothed_motion hf.compact v hh hh₁ hvan hh₂ i j) moderate_product
  have hlim := (hlim₁.add hlim₂).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [hn.eventually he,hn.eventually hloc,hn.eventually (hroom.placed (A := A) hp hb),
    hweight,hC,hn.eventually (eventually_gt_atTop 0)] with u h₁ h₂ h₃ h₄ h₅ hu
  let b := mesh (n u)
  let R := roots f r D (n u)
  let ratio := (z b).val / (z₁ b).val
  have hz₁ : 0 < (z₁ b).val := (z₁ b).property
  have hr₁ : 0 ≤ ratio := div_nonneg (z b).property.le hz₁.le
  have hr₂ : ratio ≤ C' := (div_le_iff₀ hz₁).mpr (h₅.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) hz₁.le))
  have hsum : ∑ x ∈ places b hf.compact, weigh b f x *
      defect hν W Y k α κ A a.val (n u) l x v P R =
      -(∑ i, ∫ σ, product S z₁ b l (smoothed b (h u) hf.compact v i) σ ∂ν.toMeasure) -
        measured ν (tensor W ν Y k A (n u) a.val) P (n u) R (product S z₁ b l (g u)) := by
    simp only [defect,mul_sub,Finset.sum_sub_distrib]
    rw [drift_sum hS z₁ (h u) hf.compact l v,← measured_sum (ν := ν) (p := n u) h₂ P R _ _
      (fun x _ => continuous_probe z₁ (n u) (h u) l x)]
    refine congrArg (_ - measured ν _ P (n u) R ·) (funext fun σ => ?_)
    exact word_sum hf.compact hS (h u) l σ
  have hbound : |∑ x ∈ places b hf.compact, weigh b f x *
      defect hν W Y k α κ A a.val (n u) l x v P R| ≤ E * (B * a.val^δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun x => |weigh b f x| * (B * a.val^δ)) fun x hx => ?_) ?_
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (h₁ (side_bounds hD₀ hu).2.2 (h₃ x fun i => ?_) l) (abs_nonneg _)
      exact subset_tsupport _ ((finite_position_support b (hf.compact i)).mem_toFinset.mp
        (Fintype.mem_piFinset.mp hx i))
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h₄ (by positivity)
  have hz₂ (q : Fin m → RealTest) : product S z b l q = fun σ => ratio^m * product S z₁ b l q σ :=
    funext fun σ => unit_change z₁ z b l q σ
  have hm₂ : measured ν (tensor W ν Y k A (n u) a.val) P (n u) R (product S z b l (g u)) =
      ratio^m * measured ν (tensor W ν Y k A (n u) a.val) P (n u) R (product S z₁ b l (g u)) := by
    have := measured_sum (ν := ν) (p := n u) h₂ P R (Finset.univ : Finset Unit) (fun _ => ratio^m)
      (Y := fun _ => product S z₁ b l (g u)) fun _ _ => product_continuous l hS b fun i => (hg₁ i).support u
    simp only [Finset.univ_unique,Finset.sum_singleton] at this
    rw [← this,hz₂]
  have hd₂ (i : Fin m) : (∫ σ, product S z b l (smoothed b (h u) hf.compact v i) σ ∂ν.toMeasure) =
      ratio^m * ∫ σ, product S z₁ b l (smoothed b (h u) hf.compact v i) σ ∂ν.toMeasure := by
    rw [hz₂,integral_const_mul]
  change |measured ν (tensor W ν Y k A (n u) a.val) P (n u) R (product S z b l (g u)) +
    ∑ i, ∫ σ, product S z b l (smoothed b (h u) hf.compact v i) σ ∂ν.toMeasure| ≤ _
  rw [hm₂,Finset.sum_congr rfl fun i _ => hd₂ i,← Finset.mul_sum,← mul_add,abs_mul,
    abs_of_nonneg (pow_nonneg hr₁ m),← abs_neg,neg_add,← sub_eq_neg_add,← hsum]
  refine (mul_le_mul (pow_le_pow_left₀ hr₁ hr₂ m) hbound (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end

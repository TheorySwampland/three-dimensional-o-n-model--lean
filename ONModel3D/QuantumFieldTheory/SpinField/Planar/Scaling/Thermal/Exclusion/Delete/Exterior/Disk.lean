module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import Mathlib.Tactic.FinCases

/-! A single moving source on a full coordinate ray. The two
reflecting planes are twelve probe radii from the centers. Thus the
disk bound only uses separated first predictions of the reflected
readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed (prediction_mirror)
open Stress.Fixed.Construction.Transfer (productWord reflect translate_disk)
open Stress.Fixed.Gap.Compact (ProductControl ApartAt)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)
variable {X Y : Observable} {k : ℕ} {q : Fin 3}

def visit (X : Observable) (x : Site) : Observable := fun σ => X (shift x σ)

private theorem reflected_cost (hc : ProductControl (XY.freeState betaChi) C)
    (n : Normal) (b : ℤ) (x : Site) (hk : 2 ≤ k)
    (hx : 20 * (k : ℝ) < dist x (n.mirror b x))
    (hf : IsBoundedObservable X) (hs : DependsOn X (box k : Set Site)) :
    reflect n vacuum b (visit X x) (visit X x) ≤ C ^ 2 * (prediction X k) ^ 2 := by
  let Y : Observable := fun σ => X (σ ∘ n.mirror 0)
  let p : Fin 2 → Site := ![x,n.mirror b x]
  let W : Fin 2 → Observable := ![X,Y]
  have ha : ApartAt p (fun _ => k) := by
    intro i j hij
    have hu : 10 * ((k : ℝ) + k) < dist x (n.mirror b x) := by linarith only [hx]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hu
    · exact hu.trans_eq (dist_comm _ _)
    · exact (hij rfl).elim
  have hb (i : Fin 2) : IsBoundedObservable (W i) := by
    fin_cases i
    · exact hf
    · obtain ⟨hm,K,hK⟩ := hf
      exact ⟨hm.comp (Measurable.of_eval fun _ => measurable_pi_apply _),K,fun _ => hK _⟩
  have hl (i : Fin 2) : DependsOn (W i) (box k : Set Site) := by
    fin_cases i
    · exact hs
    · intro σ τ he
      apply hs
      intro v hv
      have hu := (n.mirror_isometry 0).dist_eq v 0
      rw [show n.mirror 0 0 = 0 by simp,dist_zero_right,dist_zero_right] at hu
      exact he _ (Critical.mem_box_norm.mpr (hu.le.trans (Critical.mem_box_norm.mp hv)))
  have hv : reflect n vacuum b (visit X x) (visit X x) =
      productWord (XY.freeState betaChi) W p := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [Fin.prod_univ_two]
    change X (shift x σ) * X (shift x (σ ∘ n.mirror b)) =
      X (shift x σ) * X ((shift (n.mirror b x) σ) ∘ n.mirror 0)
    refine congrArg (X (shift x σ) * ·) (congrArg X ?_)
    funext u
    change σ (n.mirror b (x+u)) = σ (n.mirror b x + n.mirror 0 u)
    rw [n.mirror_eq b (x+u),n.mirror_eq b x,n.mirror_zero,map_add,add_smul]
    congr 1
    abel
  rw [hv]
  refine (le_abs_self _).trans ((hc (fun _ => hk) ha hb hl).trans_eq ?_)
  rw [Fin.prod_univ_two]
  change C ^ 2 * (prediction X k * prediction (fun σ => X (σ ∘ n.mirror 0)) k) = _
  rw [prediction_mirror,sq (prediction X k)]

private theorem visit_local (x : Site) (hf : IsBoundedObservable X)
    (hs : DependsOn X (box k : Set Site)) :
    IsLocalL2 vacuum ((x + ·) '' (box k : Set Site)) (visit X x) := by
  obtain ⟨hm,B,hB⟩ := hf.translate x
  refine ⟨hm, MemLp.of_bound hm.aestronglyMeasurable B (.of_forall ?_), ?_⟩
  · intro σ
    exact (Real.norm_eq_abs _).trans_le (hB σ)
  · intro σ τ he
    exact hs (fun z hz => he (x+z) ⟨z,hz,rfl⟩)

private theorem visit_support (x : Site) :
    ((x + ·) '' (box k : Set Site)) ⊆ Metric.closedBall x k := by
  rintro _ ⟨z,hz,rfl⟩
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  exact Critical.mem_box_norm.mp hz

theorem disk (hc : ProductControl (XY.freeState betaChi) C) (q : Fin 3)
    (hk : 2 ≤ k) {x : Site} (hx : 32 * (k : ℤ) ≤ x q)
    (hf : IsBoundedObservable X) (hs : DependsOn X (box k : Set Site))
    (hg : IsBoundedObservable Y) (hu : DependsOn Y (box k : Set Site))
    {a : ℝ} (ha : 0 < a) (hr : s ≤ (k : ℝ) * a) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 s) ∧
      (∀ z ∈ Metric.ball 0 s, ‖H z‖ ≤
        (C ^ 2 * (prediction Y k) ^ 2 + C ^ 2 * (prediction X k) ^ 2) / 2) ∧
      ∀ i : ℤ, |(i : ℝ) * a| < s → H (((i : ℝ) * a : ℝ) : ℂ) =
        ((∫ σ, X σ * Y (shift (i • (Normal.axis q).v + x) σ) ∂vacuum : ℝ) : ℂ) := by
  let n := Normal.axis q
  let b := 2 * x q - 24 * (k : ℤ)
  let p := x q - 24 * (k : ℤ)
  have he : b - 2 * p = 24 * (k : ℤ) := by unfold b p; ring
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ht : n.ht x = 2 * x q := Normal.axis_ht q x
  have h₁ : (b : ℝ) + 2 * k ≤ n.ht x := by
    rw [ht]
    unfold b
    push_cast
    linarith
  have h₂ : (n.ht 0 : ℝ) + 2 * k ≤ ((b - 2 * p : ℤ) : ℝ) := by
    rw [he,map_zero]
    push_cast
    linarith
  have h₃ : s ≤ (p : ℝ) * a :=
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show (k : ℤ) ≤ p by unfold p; omega))
      ha.le)
  obtain ⟨H,hH,hB,hI⟩ := translate_disk n (NonGaussian.Threshold.reflected free_at_chi).1
    ((box k).finite_toSet.image (x + ·)) ((box k).finite_toSet.image (0 + ·))
    ((visit_support x).trans (n.closedBall_subset_upper h₁))
    ((visit_support 0).trans (n.closedBall_subset_lower h₂))
    (visit_local x hg hu) (visit_local 0 hf hs) ha h₃
  refine ⟨H,hH,fun z hz => (hB z hz).trans ?_,fun i hi => (hI i hi).trans ?_⟩
  · refine div_le_div_of_nonneg_right (add_le_add
      (reflected_cost hc n b x hk ?_ hg hu) (reflected_cost hc n (b - 2*p) 0 hk ?_ hf hs))
      (by norm_num)
    · rw [n.dist_mirror,ht]
      unfold b
      push_cast
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · rw [n.dist_mirror,he,map_zero]
      push_cast
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · apply congrArg Complex.ofReal
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h₄ : shift (N := 2) 0 σ = σ := by funext v; simp [shift]
    have h₅ : shift x (shift (i • n.v) σ) = shift (i • n.v + x) σ := by
      funext v
      simp [shift,add_assoc]
    change Y (shift x (shift (i • n.v) σ)) * X (shift 0 σ) =
      X σ * Y (shift (i • n.v + x) σ)
    rw [h₄,h₅,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Limit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local quadratic error bounds all finite word masses in the full free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (center tile width mem_move_box)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : Type} [Fintype A]
    {l : ℕ} {P Q : Sensor A 0 l} {H d : ℝ}

private theorem origin_depends (P Q : Sensor A 0 l) :
    DependsOn (P.distance Q 0) (box l : Set Site) := by
  intro σ τ h
  have ht : (tile 0 l 0 : Set Site) = (box l : Set Site) := by
    ext x
    change x ∈ tile 0 l 0 ↔ x ∈ box l
    rw [tile,center,smul_zero,zero_add,mem_move_box,sub_zero,← mem_box_norm]
  have he : Set.EqOn σ τ (tile 0 l 0 : Set Site) := ht ▸ h
  unfold Sensor.distance
  exact Finset.sum_congr rfl fun a _ =>
    congrArg abs (congrArg₂ (· - ·) (P.support 0 a he) (Q.support 0 a he))

omit [Fintype A] in
private theorem state_comparison {r : ℕ} {F : Observable}
    (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hp : Pin H) (hr : 0 < r)
    (hF : IsBoundedObservable F) (hs : DependsOn F (box r : Set Site)) :
    (∫ σ, |F σ| ∂ν.toMeasure) ≤ H * ∫ σ, |F σ| ∂(freeCube r).toMeasure := by
  have hf : ∀ᶠ m in atTop, WallGate.Family (box m) (fun _ : Unit => box (4*r))
      (fun _ => box r) (fun _ => cubeWall (4*r)) := by
    filter_upwards [eventually_ge_atTop (4*r)] with m hm
    exact ⟨fun _ => Cut.box_subset hm, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
      fun _ => Cut.box_subset (by omega), fun _ => Finset.sdiff_subset,
      fun _ => WallGate.cube_disjoint hr,
      fun _ => Finset.inter_subset_left.trans (WallGate.cube_inside (by omega))⟩
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hb := WallGate.limit_estimate NonGaussian.Threshold.betaChi_pos.le
    (fun m => ⟨0,WallGate.origin_mem m⟩) (C := fun _ => H) (fun _ => hH) ht
    (μ := fun _ => freeCube r) (fun _ => tendsto_const_nhds) hf
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ _ => hp r hr) (F := fun _ => F) (fun _ => hF) (fun _ => hs)
  simpa only [Fintype.prod_unique] using hb

private theorem distance_le (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hp : Pin H)
    (hP : Repeated l P.read) (hQ : Repeated l Q.read) (hd0 : 0 ≤ d)
    (hd : (∫ σ, (P.distance Q 0 σ)^2 ∂(freeCube (reference l)).toMeasure) ≤ d^2) (i : Site) :
    (∫ σ, P.distance Q i σ ∂ν.toMeasure) ≤ Real.sqrt H * d := by
  have ht (j : Site) : IsBoundedObservable (P.distance Q j) :=
    ⟨(P.distance_test Q j).1,2,(P.distance_test Q j).2⟩
  have hr : 0 < reference l := by unfold reference width; omega
  have hl : l ≤ reference l := by unfold reference width; omega
  have hlocal : DependsOn (fun σ => (P.distance Q 0 σ)^2) (box (reference l) : Set Site) := by
    intro σ τ h
    exact congrArg (· ^ (2 : ℕ)) (origin_depends P Q (fun x hx => h x (Cut.box_subset hl hx)))
  have hb := state_comparison hν hH hp hr
    (show IsBoundedObservable (fun σ => (P.distance Q 0 σ)^2) by
      simpa only [pow_two] using (ht 0).mul (ht 0)) hlocal
  have habs (σ : SpinConfiguration 2) : |(P.distance Q 0 σ)^2| = (P.distance Q 0 σ)^2 :=
    abs_of_nonneg (sq_nonneg _)
  simp only [habs] at hb
  have hν' : IsTranslationInvariant ν := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact XY.freeState_stationary NonGaussian.Threshold.betaChi_pos.le
  have hbound : (∫ σ, (P.distance Q i σ)^2 ∂ν.toMeasure) ≤ H * d^2 := by
    rw [hP.square hQ hν' i]
    exact hb.trans (mul_le_mul_of_nonneg_left hd hH.le)
  let F := P.distance Q i
  let a := ∫ σ, F σ ∂ν.toMeasure
  have hi : Integrable F ν.toMeasure := (ht i).integrable ν
  have hs : Integrable (fun σ => F σ ^ 2) ν.toMeasure := by
    simpa only [pow_two] using ((ht i).mul (ht i)).integrable ν
  have hm : Integrable (fun σ => (2*a)*F σ) ν.toMeasure := hi.const_mul (2*a)
  have hsub : Integrable (fun σ => F σ ^ 2 - (2*a)*F σ) ν.toMeasure := hs.sub hm
  have he (σ) : (F σ - a)^2 = F σ ^ 2 - (2*a)*F σ + a^2 := by ring
  have hv : 0 ≤ ∫ σ, (F σ - a)^2 ∂ν.toMeasure := integral_nonneg fun _ => sq_nonneg _
  simp_rw [he] at hv
  rw [integral_add hsub (integrable_const (a^2)),integral_sub hs hm,
    integral_const_mul,integral_const,probReal_univ,one_smul] at hv
  have ha : a^2 ≤ ∫ σ, F σ ^ 2 ∂ν.toMeasure := by
    change 0 ≤ (∫ σ, F σ ^ 2 ∂ν.toMeasure) - (2*a)*a + a^2 at hv
    nlinarith only [hv]
  calc
    a ≤ Real.sqrt (H*d^2) := Real.le_sqrt_of_sq_le (ha.trans hbound)
    _ = Real.sqrt H * d := by rw [Real.sqrt_mul hH.le,Real.sqrt_sq hd0]

theorem mass_distance (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hp : Pin H)
    (hP : Repeated l P.read) (hQ : Repeated l Q.read) (hd0 : 0 ≤ d)
    (hd : (∫ σ, (P.distance Q 0 σ)^2 ∂(freeCube (reference l)).toMeasure) ≤ d^2)
    {N : ℕ} (v : Word A N) :
    |P.mass ν v - Q.mass ν v| ≤ (box N).card * Real.sqrt H * d := by
  refine (Meet.Restart.mass_distance ν P Q v).trans ?_
  calc
    _ ≤ ∑ _ : ↥(box N), Real.sqrt H * d :=
      Finset.sum_le_sum fun i _ => distance_le hν hH hp hP hQ hd0 hd i.val
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end

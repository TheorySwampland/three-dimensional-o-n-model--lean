module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Truncation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio

/-!
# Three separated boxes for a response measurement

The two magnetic predictions are uniformly bounded at a fixed physical
separation. Truncating the full cubic orbit of the other observation
then removes the boundedness restriction at each fixed lattice scale.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open ContactGrid
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

namespace Response

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {b : Spacing} {r : ℕ} {C U : ℝ} {x : Sites} {X : Observable} {p : Part}

private theorem bounded_pair (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hx : Apart x r) (hw : WallBound ν x r C) (hc : 0 < C)
    (hp : ∀ i : Fin 2, prediction (fun σ => (z b).val * (σ 0).val i) r ≤ U)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site))
    (k : Fin 3) (l : Colors) :
    |wordAt ν z b l (orientation X k) x| ≤ C * U ^ 2 * prediction X r := by
  let Y (j : Fin 2) : Observable := fun σ => (z b).val * (σ 0).val (l j)
  let F : Fin 3 → Observable := Fin.cons (orientation X k) Y
  have hF (i : Fin 3) : IsBoundedObservable (F i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hX.reindex _
    · exact (coordinate_bounded 0 (l j)).smul _
  have hS (i : Fin 3) : DependsOn (F i) (box r : Set Site) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · intro σ τ he
      exact hs fun u hu => he _ (signedPermutation_mem_box (facePermutation k)
        (fun _ => true) hu)
    · intro σ τ he
      have h0 : (0 : Site) ∈ box r := by simp [box]
      change Y j σ = Y j τ
      simp only [Y, he _ h0]
  have he (σ : SpinConfiguration 2) :
      boxWord x F σ = orientation X k (QFTInfra.Lattice.MaximalCorrelation.translate (x 0) σ) *
        spinWord z b l (Fin.tail x) σ := by
    rw [boxWord, Fin.prod_univ_succ]
    simp only [F, Fin.cons_zero, Fin.cons_succ, Y, QFTInfra.Lattice.MaximalCorrelation.translate,
      add_zero, spinWord, Fin.tail]
  have hb := hw.estimate hν hr hx hF hS
  simp only [he] at hb
  refine hb.trans ?_
  rw [Fin.prod_univ_succ]
  have hrot : prediction (orientation X k) r = prediction X r :=
    prediction_signedPermutation X r (facePermutation k) (fun _ => true)
  simp only [F, Fin.cons_zero, Fin.cons_succ, hrot]
  rw [mul_assoc C, mul_comm (U ^ 2)]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply mul_le_mul_of_nonneg_left _ (prediction_nonneg _ _)
  rw [← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) fun j _ => hp (l j)

private theorem tendsto_wordAt_cut (hν : IsFreeBoundaryState betaChi ν)
    (hX : IntegrableProbe p X) (z : Spacing → Spacing) (b : Spacing)
    (k : Fin 3) (l : Colors) (x : Sites) :
    Tendsto (fun j => wordAt ν z b l (orientation (orbitCut X j) k) x)
      atTop (𝓝 (wordAt ν z b l (orientation X k) x)) := by
  let P (σ : SpinConfiguration 2) :=
    (QFTInfra.Lattice.MaximalCorrelation.translate (x 0) σ) ∘
      signedPermutation (facePermutation k) (direction ∘ fun _ => true)
  let Q := spinWord z b l (Fin.tail x)
  have hi := orientation_integrable hν (hX.integrable_state hν) x k z b l
  refine tendsto_integral_of_dominated_convergence
    (fun σ => |X (P σ) * Q σ|) ?_ hi.abs ?_ ?_
  · exact fun j => (orientation_integrable hν
      ((orbitCut_bounded hX.measurable j).integrable ν) x k z b l).aestronglyMeasurable
  · intro j
    filter_upwards with σ
    change ‖orbitCut X j (P σ) * Q σ‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (orbitCut_bound _ _ _).1 (abs_nonneg _)
  · filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [orbitCut_eventually X (P σ)] with j hj
    exact congrArg (· * Q σ) hj.symm

theorem threeBox (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (hp : SpinPrediction z) : ThreeBox ν z := by
  intro L hL hi
  obtain ⟨ρ, hρ, hsep⟩ := exists_apart_radius hL hi
  obtain ⟨C, hC, hc⟩ := hw 3
  have ht : Tendsto (fun n : ℕ => (mesh n).val * (⌊ρ * n⌋₊ : ℝ)) atTop (𝓝 ρ) := by
    refine ((tendsto_nat_floor_mul_div_atTop hρ.le).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mesh_val hn, ← div_eq_inv_mul]
    rfl
  obtain ⟨U, hU, hu⟩ := hp mesh (fun n => ⌊ρ * n⌋₊) ρ mesh_vanishing hρ ht
  have ht' := tendsto_nat_floor_mul_atTop ρ hρ
  refine ⟨ρ, hρ, C * U ^ 2, by positivity, ?_⟩
  filter_upwards [hu, ht'.eventually hc, ht'.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hn hw' hr hn' x hx p X hX hs k l
  have hx' := hsep (mesh n) x hx
  rw [mesh_val hn', inv_inv] at hx'
  have hs' := dependsOn_box_mono (Nat.sub_le ⌊ρ * n⌋₊ 1) hs
  refine le_of_tendsto_of_tendsto (tendsto_wordAt_cut hν hX z (mesh n) k l x).abs
    ((hX.tendsto_prediction hs' hr le_rfl).const_mul _) (Eventually.of_forall fun j => ?_)
  exact bounded_pair hν hr hx' (hw' x hx') hC hn (orbitCut_bounded hX.measurable j)
    (orbitCut_dependsOn hs' j) k l

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Scale

/-! For an interior magnetic variable, prediction on the open shell is
itself an interior limit. It gives the same pairings as the input against
all magnetic variables in the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Planar.Recovery
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe Vector read)
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {Y : Thermal.Bond.Test}

open Thermal.Bond.Single.Collar (project germ)
open Planar.Recovery.Separation (Conditional)

variable {x y : Magnetic Q} {B : ℝ}

theorem interior_norm (hs : Scales Q Δ)
    (hx : AEStronglyMeasurable[info core] x Q.toMeasure) (hB : ‖project 1 x‖ < B) :
    ∃ r : ℝ, 1/8 < r ∧ r < 1/4 ∧ ‖restrict (band r) x‖ ≤ B := by
  let ε := (B - ‖project 1 x‖)/3
  have he : 0 < ε := div_pos (sub_pos.mpr hB) (by norm_num)
  obtain ⟨F,_,hf⟩ := approximate hx he
  let s : ℕ → Spacing := fun i => ⟨1+1/((i:ℝ)+1),show (0:ℝ) < _ by positivity⟩
  have hs' (i : ℕ) : 1 < (s i).val := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto (fun i => (s i).val) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hp := Outer.at_probe hs (fun i => (hs' i).le) ht F
  obtain ⟨i,hi,hj⟩ := ((ht.eventually_lt_const one_lt_two).and
    (Metric.tendsto_nhds.mp hp _ he)).exists
  let t := reciprocalScale (s i)
  let r := t.val/4
  have hr : 1/8 < r := by
    unfold r
    have h : (1:ℝ)/2 < t.val := by
      rw [one_div]
      exact (inv_lt_inv₀ zero_lt_two (s i).property).mpr hi
    linarith only [h]
  have hr' : r < 1/4 := div_lt_div_of_pos_right (inv_lt_one_of_one_lt₀ (hs' i)) (by norm_num)
  refine ⟨r,hr,hr',?_⟩
  let z := restrict (band r) x
  let p := probe Q F
  let u := action hs t p
  have hz := restrict_measurable (band r) x
  have hg : Germ t.val z := by
    apply Collar.mem.mp
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    refine hz.mono (info_mono ?_)
    intro a ha
    exact ⟨ha.1,ha.2.trans (by unfold r at hr; linarith only [hr])⟩
  have h₁ : ‖project t.val u‖ ≤ ‖project 1 p‖ :=
    le_of_sq_le_sq (Collar.contract hs t F) (norm_nonneg _)
  have h₂ : ‖project 1 p‖ ≤ ‖project 1 x‖ + ε := by
    refine (norm_le_norm_sub_add _ (project 1 x)).trans ?_
    rw [add_comm _ ε]
    refine add_le_add ?_ le_rfl
    unfold project
    rw [← map_sub]
    refine ((Collar.subspace Q 1).norm_starProjection_apply_le _).trans ?_
    rw [norm_sub_rev,← dist_eq_norm]
    exact hf.le
  have h₃ : ‖x-u‖ ≤ ε+ε := by
    rw [← dist_eq_norm]
    exact (dist_triangle _ p _).trans (add_le_add hf.le ((dist_comm p u).trans_le hj.le))
  have h₄ : ⟪z,z⟫_ℝ = ⟪x,z⟫_ℝ := inner_condExpL2_eq_inner_fun (info_le _) x z hz
  have h₅ := real_inner_le_norm (x-u) z
  rw [inner_sub_left,← h₄,real_inner_self_eq_norm_sq,← Collar.inner hg] at h₅
  have h₆ := (real_inner_le_norm (project t.val u) z).trans
    (mul_le_mul_of_nonneg_right (h₁.trans h₂) (norm_nonneg _))
  rcases (norm_nonneg z).eq_or_lt with h₀|h₀
  · exact h₀.ge.trans ((norm_nonneg _).trans hB.le)
  change ‖z‖ ≤ B
  apply le_of_mul_le_mul_right _ h₀
  have h₇ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg z)
  unfold ε at h₆ h₇
  linarith only [h₅,h₆,h₇]

theorem shell (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hs : Scales Q Δ)
    (hx : AEStronglyMeasurable[info core] x Q.toMeasure)
    (hy : AEStronglyMeasurable[info exterior] y Q.toMeasure) :
    AEStronglyMeasurable[info interior] (project 1 x) Q.toMeasure ∧
    ⟪project 1 x,y⟫_ℝ = ⟪x,y⟫_ℝ := by
  let v := project 1 x
  let U := lpMeas ℝ ℝ (info interior) 2 Q.toMeasure
  let E := (U : Set (Magnetic Q)) ∩ {z | ⟪z,y⟫_ℝ = ⟪x,y⟫_ℝ}
  have he : IsClosed E :=
    (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := Q.toMeasure) (info_le _)).inter
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  suffices hv : v ∈ closure E by
    rw [he.closure_eq] at hv
    exact ⟨mem_lpMeas_iff_aestronglyMeasurable.mp hv.1,hv.2⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let B := Real.sqrt (‖v‖^2 + ε^2/2)
  have hB : ‖v‖ < B := Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))
  obtain ⟨r,hr,hr',hb⟩ := interior_norm hs hx hB
  let z := restrict (band r) x
  have hsub : band r ⊆ interior := fun _ hy =>
    ⟨lt_trans (by norm_num : (0:ℝ) < 1/8) (hr.trans hy.1),hy.2⟩
  have hz : z ∈ U := mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((restrict_measurable (band r) x).mono (info_mono hsub))
  have hg := split hν hS hf h hr hr'
  have hp : ⟪z,v⟫_ℝ = ‖v‖^2 :=
    (hg.pairing hx (exterior_prediction (germ 1 x))).trans
      ((Collar.inner (germ 1 x)).symm.trans (real_inner_self_eq_norm_sq _))
  refine ⟨z,⟨hz,hg.pairing hx hy⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  have hsq : ‖z‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [show B^2 = ‖v‖^2 + ε^2/2 from Real.sq_sqrt (by positivity)] at hsq
  rw [norm_sub_sq_real,hp]
  linarith only [hsq,sq_pos_of_pos hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual
end

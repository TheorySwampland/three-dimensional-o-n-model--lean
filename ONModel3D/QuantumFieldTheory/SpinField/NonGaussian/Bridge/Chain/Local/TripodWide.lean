module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodBound

/-! Two legs from arbitrary windows to one double at the origin. The windows may contain the origin and may overlap. The lattice sums converge to the product of the two convolutions with the magnetic profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel)
open Harmonic.Pair (profile)
open Harmonic.Limit (value)
open Harmonic.Spatial (point index Lift)
open Qualification (amplitude amplitude_pos)
open Critical (mem_box_norm)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α ρ M : ℝ}
  {n L : ℕ} {a b : Point 2 → ℝ}


theorem nearness_cell (n : ℕ) {X : Point 2} (hX : X ≠ 0) : nearness n (index n X) ≤ 2/‖X‖ := by
  have h := Harmonic.Volume.radius_control n hX
  rwa [Harmonic.Volume.meshRadius,Nat.cast_max,Nat.cast_one,NearLeg.cast_radius] at h

/-- An inverse power of the distance below three is integrable on every ball. -/
theorem power_integrable (hρ : ρ < 3) (R : ℝ) :
    IntegrableOn (fun X : Point 2 => (2/‖X‖)^ρ) (Metric.closedBall 0 R) := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  refine IntegrableOn.mono_set (t := Metric.ball (0:Point 2) (R+1)) ?_ (Metric.closedBall_subset_ball (lt_add_one R))
  refine integrableOn_ball_of_norm_le_rpow (C := (2:ℝ)^ρ) (α := ρ) (by omega) (by rw [hd]; exact_mod_cast hρ) ?_ ?_
  · refine .of_forall fun X => ?_
    rw [Real.norm_of_nonneg (by positivity),Real.div_rpow zero_le_two (norm_nonneg _),Real.rpow_neg (norm_nonneg _),
      div_eq_mul_inv]
  · exact ((measurable_const.div measurable_norm).pow_const ρ).aestronglyMeasurable

/-- A product of two integrable functions of two points. -/
theorem pair_integrable {f g : Point 2 → ℝ} {R : ℝ} (hf : IntegrableOn f (Metric.closedBall 0 R))
    (hg : IntegrableOn g (Metric.closedBall 0 R)) :
    IntegrableOn (fun X : Fin 2 → Point 2 => f (X 0)*g (X 1)) (Metric.closedBall 0 R) := by
  have hm : MeasurableSet (Metric.closedBall (0:Point 2) R) := Metric.isClosed_closedBall.measurableSet
  have h := (hf.integrable_indicator hm).mul_prod (hg.integrable_indicator hm)
  have hq := (volume_preserving_finTwoArrow (Point 2)).integrable_comp_of_integrable h
  refine (hq.integrableOn (s := Metric.closedBall 0 R)).congr_fun (fun X hX => ?_) Metric.isClosed_closedBall.measurableSet
  have hX' := mem_closedBall_zero_iff.mp hX
  have h0 := (norm_le_pi_norm X 0).trans hX'
  have h1 := (norm_le_pi_norm X 1).trans hX'
  simp only [Function.comp_apply,MeasurableEquiv.finTwoArrow_apply]
  rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h0),indicator_of_mem (mem_closedBall_zero_iff.mpr h1)]

theorem origin_lift (U : Ultrafilter ι) (v : ι → ℕ) : Lift (U:Filter ι) v (fun _ (_ : Unit) => (0:Site)) fun _ => 0 := by
  intro _
  have (i : ι) : point (v i) (0:Site) = 0 := by
    have := Harmonic.Volume.snap_norm (v i) (0:Site)
    rw [norm_zero,zero_div] at this
    exact norm_eq_zero.mp this
  simp only [this]
  exact tendsto_const_nhds

variable (W : World ν η U v)
include W

/-- Two legs from arbitrary windows to the origin. -/
theorem wide_legs (ha : Continuous a) (hb : Continuous b) (hA : Bump a M L) (hB : Bump b M L) :
    (Integrable fun X : Fin 2 → Point 2 => weighted ν (U:Filter ι) v ![a,b] crossLabel (Sum.elim X fun _ => 0)) ∧
      Tendsto (fun i => smear ν (v i) ![a,b] crossLabel fun _ => 0) U (𝓝 (legsValue ν U v a b 0)) := by
  have hν := W.joint.free
  obtain ⟨ρ,C,hρ,hρ',hC,he⟩ := vertex_envelope W (L+1) (by omega)
  let e (s : ℝ) (X : Point 2) : ℝ := (2/‖X‖)^s
  let B (X : Fin 2 → Point 2) : ℝ := C*(e ρ (X 0)*e 2 (X 1)+e 2 (X 0)*e ρ (X 1))
  have hB₀ : 0 ≤ B := fun X => by simp only [B,e,Pi.zero_apply]; positivity
  have iB : IntegrableOn B (Metric.closedBall 0 ((L:ℝ)+1)) := by
    have h₁ := power_integrable hρ' ((L:ℝ)+1)
    have h₂ := power_integrable (by norm_num : (2:ℝ) < 3) ((L:ℝ)+1)
    exact ((pair_integrable h₁ h₂).add (pair_integrable h₂ h₁)).const_mul C
  have bk (k : Fin 2) : Bump (![a,b] k) M L := by fin_cases k; exacts [hA,hB]
  refine smear_limit W.joint (Nat.cast_nonneg L) (fun k => ?_) (fun k => (bk k).support) crossLabel (origin_lift U v)
    (fun _ _ _ => rfl) iB hB₀ ?_
  · fin_cases k; exacts [ha,hb]
  filter_upwards [he] with i hi X hX hinj hp
  have hA' := Threshold.axial_pos hν (2^(v i))
  have hB' := amplitude_pos hν (2^(v i))
  have hc := cross_kernel hν (2^(v i)) (cells (v i) X) fun _ => 0
  refine hc.le.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hne (k : Fin 2) : X k ≠ 0 := (Sum.elim_injective.mp hinj).2.2 k ()
  have hin (k : Fin 2) : cells (v i) X k ∈ box ((L+1)*2^(v i)) :=
    box_grow (Nat.le_succ L) (in_box ((bk k).support _ (hp k)))
  have hcell (k : Fin 2) : nearness (v i) (cells (v i) X k) ≤ 2/‖X k‖ := nearness_cell (v i) (hne k)
  have hn (k : Fin 2) := (nearness_pos (v i) (cells (v i) X k)).le
  have r₁ (k : Fin 2) : nearness (v i) (cells (v i) X k)^ρ ≤ e ρ (X k) := Real.rpow_le_rpow (hn k) (hcell k) hρ
  have r₂ (k : Fin 2) : nearness (v i) (cells (v i) X k)^2 ≤ e 2 (X k) := by
    simp only [e]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact pow_le_pow_left₀ (hn k) (by exact_mod_cast hcell k) 2
  have p₁ (k : Fin 2) (s : ℝ) : 0 ≤ e s (X k) := by simp only [e]; positivity
  refine (hi _ (hin 0) _ (hin 1)).trans ?_
  have h₁ := mul_le_mul (r₁ 0) (r₂ 1) (by positivity) (p₁ 0 ρ)
  have h₂ := mul_le_mul (r₁ 1) (r₂ 0) (by positivity) (p₁ 1 ρ)
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ C*(axial ν (2^(v i))*amplitude ν (2^(v i))))
  refine h₃.trans_eq ?_
  simp only [B]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end

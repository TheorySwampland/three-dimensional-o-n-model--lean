module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Window

/-! Window sums over the lattice along a joint limit. With the constant kernel they converge to the integral of the window, and with the two-point function in axial units to the integral against the magnetic profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter QFTInfra.Foundation
open Threshold State State.Arrival
open Bridge.Prediction (region mem_region)
open Harmonic (Limit.Joint)
open Harmonic.Spatial (point index)
open Height.Wave (Space)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η r : ℝ} {v : ℕ → ℕ} {n L : ℕ}
  {f : Space → ℝ} {o x : Site} {Λ : Finset Site}

theorem place_shift (n : ℕ) (o x : Site) : place n o x = place n 0 (x-o) := by
  ext i
  rw [place_flat,place_flat,sub_zero]

theorem place_point (n : ℕ) (x : Site) : place n 0 x = WithLp.toLp 2 (point n x) := by
  ext i
  rw [place_flat,sub_zero]
  simp [point,Harmonic.Spatial.unit,ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint,
    div_eq_inv_mul]

/-- A site outside the box is outside the window. -/
theorem box_zero (hf : Window f r) (hr : r ≤ L) (hx : x ∉ box (L*2^n)) : f (place n 0 x) = 0 := by
  refine hf.outside _ (hr.trans_lt ?_)
  rw [Critical.mem_box_norm,not_le] at hx
  refine lt_of_lt_of_le ?_ (flat_le _)
  rw [place_point,WithLp.ofLp_toLp,Harmonic.Volume.snap_norm,lt_div_iff₀ (by positivity)]
  exact_mod_cast hx

theorem sum_region {R : ℕ} (h : region o R ⊆ Λ) {F : Site → ℝ} (hF : ∀ x ∉ box R, F x = 0) :
    ∑ x : ↥Λ, F (x.val-o) = ∑ x ∈ box R, F x := by
  classical
  rw [Finset.sum_coe_sort Λ fun x => F (x-o)]
  have hi : (box R).image (o+·) ⊆ Λ := h
  rw [← Finset.sum_subset hi fun x _ hx => hF _ fun hb => hx (mem_region.mpr hb),
    Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
  exact Finset.sum_congr rfl fun x _ => by rw [add_sub_cancel_left]

theorem window_sum (hf : Window f r) (hr : r ≤ L) (h : region o (L*2^n) ⊆ Λ) (K : Site → ℝ) :
    ∑ x : ↥Λ, f (place n o x.val) * K (x.val-o) = ∑ x ∈ box (L*2^n), f (place n 0 x) * K x := by
  simp only [place_shift n o]
  exact sum_region h (F := fun x => f (place n 0 x) * K x) fun x hx => by rw [box_zero hf hr hx,zero_mul]

/-- A kernel with a limit on the cells may be tested against a window. -/
theorem cells {K : ℕ → Site → ℝ} {G B : Point 2 → ℝ} (hv : Tendsto v atTop atTop)
    (hb : ∀ᶠ i in atTop, ∀ X : Point 2, X ≠ 0 → |K i (index (v i) X)| ≤ B X)
    (hB : ∀ t, IntegrableOn B (Metric.ball 0 t))
    (hG : ∀ X : Point 2, X ≠ 0 → Tendsto (fun i => K i (index (v i) X)) atTop (𝓝 (G X)))
    (hf : Window f r) (hr : r ≤ L) :
    Tendsto (fun i => (∑ x ∈ box (L*2^(v i)), f (place (v i) 0 x) * K i x) / ((2:ℝ)^(v i))^3) atTop
      (𝓝 (∫ X : Point 2, f (WithLp.toLp 2 X) * G X)) := by
  obtain ⟨C,hC,hc⟩ := hf.capped
  let u (i : ℕ) (x : Site) := f (place (v i) 0 x) * K i x
  have hu (i : ℕ) (x : Site) (hx : x ∉ box (L*2^(v i))) : u i x = 0 := by
    change f _ * _ = 0
    rw [box_zero hf hr hx,zero_mul]
  have he (i : ℕ) : (∑ x ∈ box (L*2^(v i)), u i x) / ((2:ℝ)^(v i))^3 = ∫ X, u i (index (v i) X) := by
    have h := OrderedPhase.Rotation.integral_index (Harmonic.Volume.scale (v i)) (u i) _ (hu i)
    rw [tsum_eq_sum (hu i)] at h
    refine Eq.trans ?_ h.symm
    rw [Harmonic.Volume.scale,inv_pow]
    ring
  refine Tendsto.congr (fun i => (he i).symm) ?_
  have hn (i : ℕ) (X : Point 2) (hX : (L:ℝ)+2 ≤ ‖X‖) : f (place (v i) 0 (index (v i) X)) = 0 := by
    refine hf.outside _ (hr.trans_lt (lt_of_lt_of_le ?_ (flat_le _)))
    rw [place_point,WithLp.ofLp_toLp]
    have h₁ := (Harmonic.Volume.snap (v i) X).trans
      (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two (α := ℝ)) (n := v i)))
    have h₂ := norm_sub_norm_le X (point (v i) (index (v i) X))
    rw [norm_sub_rev] at h₂
    linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun X => (Metric.ball (0:Point 2) (L+2)).indicator (fun X => C * B X) X) ?_ ?_
    (IntegrableOn.integrable_indicator (Integrable.const_mul (hB _) C) measurableSet_ball) ?_
  · exact .of_forall fun i => ((measurable_of_countable (u i)).comp
      (OrderedPhase.Rotation.measurable_index (Harmonic.Volume.scale (v i)))).aestronglyMeasurable
  · filter_upwards [hb] with i hi
    filter_upwards [Harmonic.Volume.off] with X hX
    by_cases hx : X ∈ Metric.ball (0:Point 2) (L+2)
    · rw [Set.indicator_of_mem hx,norm_mul,Real.norm_of_nonneg (hf.nonneg _)]
      exact mul_le_mul (hc _) (hi X hX) (norm_nonneg _) hC.le
    · rw [Set.indicator_of_notMem hx]
      change ‖f _ * _‖ ≤ 0
      rw [mem_ball_zero_iff,not_lt] at hx
      rw [hn i X hx,zero_mul,norm_zero]
  · filter_upwards [Harmonic.Volume.off] with X hX
    refine Tendsto.mul ?_ (hG X hX)
    have hg := Harmonic.Spatial.grid_limit hv (tendsto_const_nhds (x := X))
    simp only [place_point]
    exact (hf.continuous.tendsto _).comp (((PiLp.continuous_toLp 2 _).tendsto X).comp hg)

theorem flat_integral (F : Space → ℝ) : (∫ X : Point 2, F (WithLp.toLp 2 X)) = ∫ x, F x :=
  (PiLp.volume_preserving_toLp (Fin 3)).integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding F

theorem window_volume (hv : Tendsto v atTop atTop) (hf : Window f r) (hr : r ≤ L) :
    Tendsto (fun i => (∑ x ∈ box (L*2^(v i)), f (place (v i) 0 x)) / ((2:ℝ)^(v i))^3) atTop
      (𝓝 (∫ x, f x)) := by
  have h := cells (K := fun _ _ => 1) (G := fun _ => 1) (B := fun _ => 1) hv
    (.of_forall fun _ _ _ => by simp) (fun _ => integrableOn_const measure_ball_lt_top.ne)
    (fun _ _ => tendsto_const_nhds) hf hr
  simpa only [mul_one,flat_integral f] using h

/-- One short leg against the two-point function. -/
theorem window_green (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hf : Window f r) (hr : r ≤ L) :
    Tendsto (fun i => (∑ x ∈ box (L*2^(v i)), f (place (v i) 0 x) * twoPoint ν x) /
      (((2:ℝ)^(v i))^3 * axial ν (2^(v i)))) atTop (𝓝 (∫ x, f x * lift (green ν v) x)) := by
  obtain ⟨C,_,hd⟩ := Harmonic.Volume.dominates h hη
  have hl := cells (K := fun i x => twoPoint ν x / axial ν (2^(v i))) h.grows hd
    (Harmonic.Volume.integrable_major C) (fun X hX => Harmonic.Volume.approx h hX) hf hr
  have he := flat_integral fun x => f x * lift (green ν v) x
  rw [← he]
  refine hl.congr fun i => ?_
  rw [mul_comm (((2:ℝ)^(v i))^3),← div_div]
  refine congrArg (· / _) ((Finset.sum_div _ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)).symm
  exact mul_div_assoc ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis.Pulse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The wall projections of two bonds of different directions agree along a
mesh. Both have the reading of the same small pair as their limit, since
the limit reads a pair and its exchanged pair with the same calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Uniqueness Uniqueness.Rank Uniqueness.Rank.Radial
open Uniqueness.Rank.Radial.Wall Uniqueness.Rank.Radial.Wall.Read
open Uniqueness.Rank.Radial.Wall.Read.Word Uniqueness.Rank.Radial.Wall.Read.Word.Unit
open Stress.Insertion.Radial hiding step
open Infrared hiding sample
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole (vacuum base)
open Stress.Fusion.Odd (Full)
open Bond.Single
open Infrared.Correlation (Plane density density_eq Active tick tick_unit)
open Equator.Rigid (normalizedKernel normalizedLaw line Measured Growth normalized_regular)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Dose.Recovery (candidate)
open Outer (calibratedPulse)
open Bond (direction)
open Barrier.Compact (StrongOn Retained)
open scoped Topology InnerProductSpace
open Exterior.Rotation (perm turn)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}
    {p : Ultrafilter ℕ} {ρ B b : ℝ} (d : Fin 3) {H : Infrared.Dipole}

theorem supported_swap {X Y : Pulse} (h : X.supported b) (he : Y.pair = swapPair d X.pair) :
    Y.supported b := by
  intro x hx
  rw [← flip_radius d x] at hx
  have h' := h (flip d x) hx
  rw [he]
  exact h'

private theorem predicted_affine (r a c : ℝ) (F : C(SpinConfiguration 2,ℝ)) :
    predicted ν r (a • F + ContinuousMap.const _ c) =
      a • predicted ν r F + predicted ν r (ContinuousMap.const _ c) := by
  unfold predicted Bond.Single.vector
  rw [← map_smul,← map_add]
  congr 1
  ext σ
  simp only [ContinuousMap.coe_mk,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [← StatisticalMechanics.integral_updateLaw,← StatisticalMechanics.integral_updateLaw,
    ← StatisticalMechanics.integral_updateLaw,← integral_const_mul,← integral_add]
  · rfl
  · exact (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  exact (ContinuousMap.const _ c).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

variable (Q) in
/-- The gain of the calibrated pair of a given shape. -/
def gain (g : Geometry (normalizedKernel Q) (dimension f Q)) (H : Infrared.Dipole) : ℝ :=
  (calibratedPulse Q g (candidate f Q) H).gain

theorem actual_swap (hS : IsRawField S) (g : Geometry (normalizedKernel Q) (dimension f Q))
    (hg : gain Q g (swapPair d H) ≠ 0) (m : ℕ) (a : Spacing) :
    ∃ c : ℝ, turned d ((small Q g H m).actual ν hS f a) =
      (gain Q g H / gain Q g (swapPair d H)) •
        (small Q g (swapPair d H) m).actual ν hS f a + ContinuousMap.const _ c := by
  let s := (Pulse.mesh m).val ^ (-(candidate f Q))
  have hs : s ≠ 0 := (Real.rpow_pos_of_pos (Pulse.mesh m).property _).ne'
  let k := (calibratedPulse Q g (candidate f Q) H).center
  let k' := (calibratedPulse Q g (candidate f Q) (swapPair d H)).center
  refine ⟨s * gain Q g H * (k' - k),?_⟩
  ext σ
  let A := Infrared.sample hS (probeUnit ν S f) a (small Q g H m).pair
  have hp : (small Q g (swapPair d H) m).pair = swapPair d (small Q g H m).pair :=
    Prod.ext (leg_swap d _ _ _) (leg_swap d _ _ _)
  have hA : Infrared.sample hS (probeUnit ν S f) a (small Q g (swapPair d H) m).pair σ =
      A (σ ∘ turn d) := by
    rw [hp,← sample_turn]
    rfl
  change s * gain Q g H * (A (σ ∘ turn d) - k) =
    gain Q g H / gain Q g (swapPair d H) * (s * gain Q g (swapPair d H) *
      (Infrared.sample hS (probeUnit ν S f) a (small Q g (swapPair d H) m).pair σ - k')) +
      s * gain Q g H * (k' - k)
  rw [hA]
  field_simp
  ring

theorem gain_pos (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) (ha : Active H) : 0 < gain Q g H := by
  obtain ⟨_,hl⟩ := Outer.level hν hS hf hw h g
  obtain ⟨_,hs⟩ := Growth.of_twist hν Current.bounded_twist
  have hb := Bond.Stationary.factor_pos (hs.unit hν hS hf h.cluster)
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) _) (sq_pos_of_pos hb))
    (Outer.strength_pos hl ha)

theorem product_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3) (hB : 0 < B)
    (hm : ∀ᶠ i in p, Retained ν ρ B (u i))
    (g : Geometry (normalizedKernel Q) (dimension f Q)) (ha : Active H)
    (hs : (calibratedPulse Q g (candidate f Q) H).supported b) (hb : 0 < b) (hb' : b < 1/8) :
    Tendsto (fun i => gain Q g H / gain Q g (swapPair d H) *
      ⟪(Bond.D ν (Bond.width 1 (u i)))⁻¹ • axis d ν (Bond.width 1 (u i)),
        direction ν (Bond.width 1 (u i)) 0⟫_ℝ) p (𝓝 1) := by
  obtain ⟨v,hv,hn,ht,hd⟩ := limit hν hS hf hw h hk hρ hr hB hm g
  let H' := swapPair d H
  have ha' : Active H' := active_swap d ha
  have hs' : (calibratedPulse Q g (candidate f Q) H').supported b := supported_swap d hs rfl
  have hg := gain_pos hν hS hf hw h g ha
  have hg' := gain_pos hν hS hf hw h g ha'
  let q := gain Q g H / gain Q g H'
  have hq : 0 < q := div_pos hg hg'
  have sc := (hw.primary hν hS hf h.cluster).2.1
  have hz (A : Infrared.Dipole) (hA : (calibratedPulse Q g (candidate f Q) A).supported b) :=
    Barrier.sequence (hQ := integrableWords_of_limit h.limit) (X := small Q g A) hν hS hf
      h.strict.tendsto_atTop h.limit sc ((calibratedPulse Q g (candidate f Q) A).shrinks
        (Δ := dimension f Q) (candidate f Q) hA hb)
  obtain ⟨w,hw',hw₁⟩ := unit_limit hν hS hf hw h g ha' hs' hb hb'
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := (ε / (2*q))^2
  have hη : 0 < η := by unfold η; positivity
  have hw₂ := hw'.norm.pow 2
  rw [hw₁,one_pow] at hw₂
  obtain ⟨m,⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩ := (((hz H hs).and (ht H b ha hs hb hb')).and
    (((hz H' hs').and (ht H' b ha' hs' hb hb')).and
      (hw₂.eventually_lt_const (show (1:ℝ) < 1+η by linarith only [hη])))).exists
  let L (A : Infrared.Dipole) (i : ℕ) := Barrier.lattice ν hS f (small Q g A m) (u i) (h.pos i)
  let e (i : ℕ) := direction ν (Bond.width 1 (u i)) 0
  have hval (A : Infrared.Dipole) (hz : Bond.Strong hS f h.pos (L A)
      (Outer.predict (1/4) ((small Q g A m).value (integrableWords_of_limit h.limit))))
      (hz' : ⟪v,(small Q g A m).value (integrableWords_of_limit h.limit)⟫_ℝ = 1) :
      Tendsto (fun i => ⟪e i,L A i⟫_ℝ) p (𝓝 1) := by
    have hh := hd.inner h.limit.1 hk (Barrier.Compact.from_strong hk hz)
    rwa [real_inner_comm,Outer.inner (Outer.germ hv le_rfl),real_inner_comm,hz'] at hh
  have hl := hval H h₁ h₂
  have hl' := hval H' h₃ h₄
  have hsq : Tendsto (fun i => ‖L H' i - e i‖^2) p
      (𝓝 (‖Outer.predict (1/4) ((small Q g H' m).value (integrableWords_of_limit h.limit))‖^2 -
        2*1 + 1)) := by
    refine ((((h₃.norm h.limit.1).mono_left hk).pow 2).sub (hl'.const_mul 2) |>.add_const 1).congr
      fun i => ?_
    rw [norm_sub_sq_real,Bond.norm_direction hν,one_pow,real_inner_comm]
  have h₅' : ‖Outer.predict (1/4) ((small Q g H' m).value
      (integrableWords_of_limit h.limit))‖^2 < 1 + η := h₅
  have hsmall : ∀ᶠ i in p, ‖L H' i - e i‖^2 < η :=
    hsq.eventually_lt_const (by linarith only [h₅'])
  filter_upwards [hsmall,Metric.tendsto_nhds.mp hl _ (half_pos hε)] with i hi hj
  let r := Bond.width 1 (u i)
  have hD := Bond.D_pos hν r
  let A := (Bond.D ν r)⁻¹ • axis d ν r
  have hA : ‖A‖ = 1 := by
    rw [norm_smul,norm_axis d hν,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD),
      inv_mul_cancel₀ hD.ne']
  have hturn : q * ⟪A,L H' i⟫_ℝ = ⟪e i,L H i⟫_ℝ := by
    obtain ⟨c,hc⟩ := actual_swap (ν := ν) (f := f) d hS g hg'.ne' m (reciprocal (u i) (h.pos i))
    have hx := inner_axis d hν r ((small Q g H m).actual ν hS f (reciprocal (u i) (h.pos i)))
    rw [hc,predicted_affine,inner_add_right,axis_mean d hν,add_zero,real_inner_smul_right] at hx
    change q * ⟪(Bond.D ν r)⁻¹ • axis d ν r,predicted ν r _⟫_ℝ =
      ⟪(Bond.D ν r)⁻¹ • Bond.P ν r 0,predicted ν r _⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_left,← hx]
    ring
  have hdiff : |⟪A,e i⟫_ℝ - ⟪A,L H' i⟫_ℝ| ≤ ‖L H' i - e i‖ := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [hA,one_mul,norm_sub_rev]
  have hroot : ‖L H' i - e i‖ < ε/(2*q) := lt_of_pow_lt_pow_left₀ 2 (by positivity) hi
  rw [Real.dist_eq] at hj ⊢
  change |q * ⟪A,e i⟫_ℝ - 1| < ε
  have hstep : |q * ⟪A,e i⟫_ℝ - q * ⟪A,L H' i⟫_ℝ| < ε/2 := by
    rw [← mul_sub,abs_mul,abs_of_pos hq]
    refine (mul_lt_mul_of_pos_left (hdiff.trans_lt hroot) hq).trans_eq ?_
    field_simp
  rw [hturn] at hstep
  calc
    _ ≤ |q * ⟪A,e i⟫_ℝ - ⟪e i,L H i⟫_ℝ| + |⟪e i,L H i⟫_ℝ - 1| := abs_sub_le _ _ _
    _ < ε/2 + ε/2 := add_lt_add hstep hj
    _ = ε := add_halves ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis

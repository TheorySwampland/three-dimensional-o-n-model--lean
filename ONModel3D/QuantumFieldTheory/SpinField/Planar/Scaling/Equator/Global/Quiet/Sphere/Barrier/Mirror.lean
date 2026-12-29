module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Critical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Correction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Choose the magnetic correction before fixing the width ratio.
The probe comparison on *all* integer widths is used for this single
choice. Only the moving readings on a proportional row are needed
to prove cancellation of the error at every mirror distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Insertion.Radial
open scoped Topology InnerProductSpace Classical

open Uniqueness (Realizes)
open Stress.Fixed.Gap.Screen.Mode

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ → ℕ}

variable {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Realizes ν S p u Q) (hs : Scales Q Δ)

include hν hS hp h hs

theorem common (hc : Conformal (Magnetic.kernel Q) Δ) :
    let K := Rigid.normalizedKernel Q
    FiniteDimensional ℝ (low K Δ) ∧
    (magneticExtension K).IsConformal (fun _ => Δ) ∧
    ∃ z : Spacing → Spacing,
      (∃ L : ℝ, 0 < L ∧ ∀ᶠ r : ℕ in atTop,
        (z (mesh r)).val^2 * boxSum ν r ≤ L*(r:ℝ)^3) ∧
      ∀ (n : ℕ → ℕ) {t : ℝ}, 0 < t → (∀ j, 0 < n j) →
        Tendsto n atTop atTop → Tendsto (fun j => (n j:ℝ) / u j) atTop (𝓝 t) →
        Row ν z K Δ n := by
  obtain ⟨hf,_,hr⟩ := critical hν hS hp h hs hc
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp h.cluster
  let c := Rigid.normalizer Q hu
  obtain ⟨L,U,hL,hU,he⟩ := calibration hν hS hp c
  have ht : Tendsto (fun j => (u j:ℝ)/u j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j => (div_self (Nat.cast_pos.mpr (h.pos j) : (0:ℝ) < u j).ne').symm
  refine ⟨hf,(hr u one_pos h.pos h.strict.tendsto_atTop ht).conformal,
    Collision.adjust c (probeUnit ν S p),⟨U,hU,?_⟩,?_⟩
  · have hu' := he (fun j => max j 1) (fun _ => zero_lt_one.trans_le (le_max_right ..))
      (tendsto_atTop_mono (fun _ => le_max_left ..) tendsto_id)
    filter_upwards [hu',eventually_ge_atTop 1] with r hr hh
    simpa only [max_eq_left hh] using hr.2
  intro n t h₀ hn hn' ht'
  have hx := hr n h₀ hn hn' ht'
  have hl := along hν hS hp h hs h₀ hn ht'
  exact ⟨hν,hn',hx.conformal,hx.bounded,points hν hS hp hn' hl hu,
    ⟨U,hU,(he n hn hn').mono fun _ h => h.2⟩,⟨L,hL,(he n hn hn').mono fun _ h => h.1⟩,
    hx.collision⟩

theorem reflected (hc : Conformal (Magnetic.kernel Q) Δ) : Reflected ν u := by
  obtain ⟨hf,hm,z,hz,hr⟩ := common hν hS hp h hs hc
  let K := Rigid.normalizedKernel Q
  let : FiniteDimensional ℝ (low K Δ) := hf
  obtain ⟨B,hB,hh⟩ := Screen.prepare hν (Period.clipped hν Current.bounded_twist)
    (Window.Ramp.Shell.single_free hν)
  obtain ⟨d,C,b,hC,hb,hcorr⟩ := Barrier.correction hν hm hz
    (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < B + 1))
  obtain ⟨D,hD,hq⟩ := poly_bound hν d hC
  let E := 2 * B + 2 * D
  refine ⟨d,max C (1 + bound E),hC.trans_le (le_max_left ..),?_⟩
  intro N hN
  have hn : 0 < N := by omega
  obtain ⟨d',C',hC',happrox⟩ := hh (1 / (N:ℝ)^12) (by positivity)
  rw [eventually_level]
  intro n hpos hg t ht hh'
  have hx := hr n ht hpos hg hh'
  obtain ⟨ρ₁,hρ₁,h₁⟩ := hx.square (inner_model (magnetic_conformal hm)) d' hC' one_pos
  obtain ⟨ρ₂,hρ₂,h₂⟩ := hx.decay (d'+d)
    (hC'.trans_le (le_max_left C' C)) E hN
  let ρ := min b (min ρ₁ ρ₂)
  have hρ : 0 < ρ := lt_min hb (lt_min hρ₁ hρ₂)
  have ha : ρ ≤ ρ₁ := (min_le_right ..).trans (min_le_left ..)
  have hu : ρ ≤ ρ₂ := (min_le_right ..).trans (min_le_right ..)
  filter_upwards [hg.eventually happrox,hg.eventually hcorr,h₁ ρ hρ ha,h₂ ρ hρ hu]
    with j hf hc hi hl i
  have hr := hpos j
  obtain ⟨P,hP,hodd,hp₂,he⟩ := hf i
  have hs : ‖input K Δ z ρ P‖ ≤ Real.sqrt (B + 1) :=
    Real.le_sqrt_of_sq_le ((hi P hP).trans (add_le_add hp₂ le_rfl))
  obtain ⟨Q,hQ,ho,hz⟩ := hc ρ hρ (min_le_left ..) _ hs (input_span hr hρ hodd)
  have hunit := (Report.unit_pos hν hr).le
  refine ⟨Q,hQ.enlarge (le_max_left ..) hunit, ho, ?_⟩
  have hzero : project K Δ (input K Δ z ρ (difference P Q)) = 0 := by
    rw [input, table_difference, map_sub]
    exact sub_eq_zero.mpr hz.symm
  have hd := hl _ (bound_difference hunit hP hQ)
    (second_difference ν (P := P) (Q := Q) hp₂ (hq (n j) hr Q hQ).1) hzero
  intro a ha' hu'
  exact (final_estimate hν P Q i hn ha' hu' (he a ha') (hd a ha' hu')).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

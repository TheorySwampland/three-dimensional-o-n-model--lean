module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two Taylor corrections of the report response at a fixed distance
from the marks. On a free wall the quadratic correction has the odd
gain and the remainder has the even gain, so both tend to zero with
the report width, uniformly in the stream. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law

open Critical NonGaussian MeasureTheory QFTInfra.Foundation Filter
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Common.Stokes
open Selection.Observation.Estimate.Ward.Detector (point)
open scoped Topology
open Response.Local (cost width WallGain Reading tendsto_gain_cost)

variable {ν : Grid.Law} {α κ A d ε ρ K : ℝ} {j k m : ℕ}

theorem half_floor (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ ρ * n / 2 ≤ (⌊ρ*n⌋₊:ℝ) := by
  have hg : Tendsto (fun n : ℕ => ρ * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  filter_upwards [hg.eventually_ge_atTop 2,eventually_gt_atTop 0] with n hn hn'
  exact ⟨hn',by linarith [Nat.lt_floor_add_one (ρ * n)]⟩

theorem scales (hp : Parameters α κ) (hA : 0 ≤ A) :
    ∀ᶠ n in atTop, Response.Root.Scale n A (reportScale α κ n) := by
  have hh := reportScale_bound hp.alpha hp.kappa
  exact Response.Root.eventual_scale hA (tendsto_nhdsWithin_iff.mpr
    ⟨hh.tendsto_zero,.of_forall fun n => reportScale_pos ..⟩) hp.length

theorem reach_ratio (hp : Parameters α κ) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, (reportBox n A (reportScale α κ n):ℝ) / ⌊ρ*n⌋₊ ≤
      (206/ρ) * width A (reportScale α κ n) := by
  filter_upwards [half_floor hρ,scales hp hA] with n hn s
  have hw : 0 < width A (reportScale α κ n) :=
    mul_pos s.spacing (zero_lt_one.trans_le s.depth)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn.1
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hn.2)]
  refine (report_bounds s).2.trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hn.2 (by positivity)))
  field_simp
  ring

theorem reach_fits (hp : Parameters α κ) (hA : 0 ≤ A) (hρ : 0 < ρ) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, b * reportBox n A (reportScale α κ n) ≤ ⌊ρ*n⌋₊ := by
  have hh := reportScale_bound hp.alpha hp.kappa
  have ht := ((Response.Local.width_tendsto hh A).const_mul (206/ρ)).const_mul (b:ℝ)
  rw [mul_zero,mul_zero] at ht
  filter_upwards [reach_ratio hp hA hρ,half_floor hρ,ht.eventually_le_const zero_lt_one]
    with n hr hn hb
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn.1
  have hL : (0:ℝ) < ⌊ρ*n⌋₊ := lt_of_lt_of_le (by positivity) hn.2
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,← div_le_one hL,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans hb

theorem reach_tends (hp : Parameters α κ) (hA : 0 ≤ A) :
    Tendsto (fun n => reportBox n A (reportScale α κ n)) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [scales hp hA,hp.length.eventually_ge_atTop (m:ℝ)] with n hs hm
  apply Nat.cast_le (α := ℝ) |>.mp
  linarith only [(report_bounds hs).1,hm,Nat.cast_nonneg (α := ℝ) m]

variable {Z : ℕ → Observable → ℝ → Prop}

theorem gained (hg : WallGain ν d Z) (hd : 0 < d) (hε : 0 < ε) (he : d+(j:ℝ) = 3+ε)
    (hp : Parameters α κ) (hA : 0 ≤ A) (hρ : 0 < ρ) (hK : 0 < K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      ∀ X, Reading ν (reportBox n A h) X (cost j A K 24 h) →
        Z (reportBox n A h) X (cost j A K 24 h) → prediction X ⌊ρ*n⌋₊ ≤ η := by
  obtain ⟨b,_,C,hC,hg⟩ := hg
  have hh := reportScale_bound hp.alpha hp.kappa
  have ht := tendsto_gain_cost hh he hε A C K 24 (show 0 < 206/ρ by positivity)
  filter_upwards [ht.eventually_le_const hη,(reach_tends hp hA).eventually hg,
    reach_fits hp hA hρ b,reach_ratio hp hA hρ,scales hp hA] with n hη' hg' hb hr s h X hX hZ
  have hw : 0 < width A h := mul_pos s.spacing (zero_lt_one.trans_le s.depth)
  have hB : 0 ≤ cost j A K 24 h := by
    have := s.spacing
    unfold cost
    have hd' : 0 < depth A h := zero_lt_one.trans_le s.depth
    positivity
  refine (hg' X _ hB hX hZ _ hb).trans (le_trans ?_ hη')
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hr hd.le) hC.le) hB

theorem free_gains (hν : IsFreeBoundaryState betaChi ν) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ WallGain ν (2+a) Response.Local.Odd ∧
      WallGain ν (1+b) (Response.Local.Centered ν) := by
  have ht := Current.bounded_twist
  have hs := Stress.Fixed.Shell.detects hν ht
  obtain ⟨a,F,ha,_,hF,ho⟩ := Displacement.oddGain_of_singleBox hν ht
    (Equator.Window.Ramp.Shell.single_free hν)
  obtain ⟨b,G,hb,hG,he⟩ := Displacement.evenGain hν ht
  exact ⟨a,b,ha,hb,Response.Local.odd_wall_gain hν ht hs ho ha hF,
    Response.Local.even_wall_gain hν ht hs he hb hG⟩

/-- Marks and roots are far apart in units of the wall. -/
def Spread (L : ℕ) (x : Fin m → Site) (R : Finset Site) : Prop :=
  (∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i - x j‖) ∧ ∀ a ∈ R, ∀ i, 24*(L:ℝ) ≤ ‖a - x i‖

theorem paired (hν : IsFreeBoundaryState betaChi ν) (hp : Parameters α κ) (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {x : Fin m → Site} {R : Finset Site}, Spread ⌊ρ*n⌋₊ x R → ∀ a ∈ R, ∀ X,
        Measurable X → Integrable X ν.toMeasure → DependsOn X (box ⌊ρ*n⌋₊ : Set Site) →
        ∀ l : Fin m → Fin 2, |pairing ν X a (probe z n h l x)| ≤ C * prediction X ⌊ρ*n⌋₊ := by
  obtain ⟨C,hC,hc⟩ := prediction_bound hν m
  have hlarge : Tendsto (fun n : ℕ => ρ * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  refine ⟨C * (2/ρ)^m,by positivity,?_⟩
  filter_upwards [half_floor hρ,scales hp hA,reach_fits hp hA hρ 1,
    (tendsto_nat_floor_atTop.comp hlarge).eventually_ge_atTop 2] with n hn s hr hL
  change 2 ≤ ⌊ρ*n⌋₊ at hL
  intro h z x R hx a ha X hm hi hd l
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn.1
  have hL' : (0:ℝ) < ⌊ρ*n⌋₊ := lt_of_lt_of_le (by positivity) hn.2
  have hle : ⌊ρ*n⌋₊ ≤ n := (Nat.floor_le_floor
    (mul_le_of_le_one_left hn'.le hu)).trans_eq (Nat.floor_natCast n)
  rw [one_mul] at hr
  refine (hc hL hle s.spacing ((by norm_num : (1:ℝ) ≤ 4).trans s.length)
    ((report_bounds s).1.trans (Nat.cast_le.mpr hr)) hx.1 (hx.2 a ha) hm hi hd l).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ m) hC.le) (Stress.Fixed.prediction_nonneg ..)
  rw [div_le_div_iff₀ hL' hρ]
  linarith only [hn.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law
end

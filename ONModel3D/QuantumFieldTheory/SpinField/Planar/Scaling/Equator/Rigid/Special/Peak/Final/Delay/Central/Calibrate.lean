module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Duration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Calibrate the derivative of the optical unit on the first unit interval.
The price carries exactly one factor of the sampled amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

open Peak Peak.Curvature
variable {δ C₀ γ : ℝ} {G : Rig ν}

theorem late {P : Sample → Prop} (h : s.Deep P) : s.Late P := by
  obtain ⟨η,hη,N,hh⟩ := h
  exact ⟨N,η,hη,hh⟩

set_option maxHeartbeats 1000000 in
theorem shift_control (s : Scene hν hS hp) :
    ∃ J > (0:ℝ), s.Late fun z =>
      ∀ v ∈ Icc (0:ℝ) 1, |codim ν (z.j + v) - codim ν z.j| ≤ J*s.size z*v := by
  have hξ : s.sampleTest.β + s.sampleTest.β < s.R.ξ := s.initial.space
  have hβ : s.sampleTest.β < 1 := by
    linarith only [s.sampleTest.power,hξ,s.R.reading.table.unit]
  obtain ⟨C,hC,η,hη,N,ha⟩ := Frame.Visit.control (E := s.sampleTest) hν s.R.hk
    s.R.rotation s.R.planes s.R.params s.R.fast s.R.small s.R.gain
    (zero_lt_one.trans_le (s.R.cost 2)) (s.R.all 2) s.R.reading.table s.R.window
    hξ s.initial.family inter_subset_right Source.Reference.test_bump
  refine ⟨C*exp 2,by positivity,late (s.deep ?_)⟩
  intro y hy ht hv
  have hl : Tendsto (fun i => (y i).L) atTop atTop :=
    tendsto_atTop_mono (fun _ => min_le_left ..) ht
  let D := max 0 N
  filter_upwards [ht.eventually_ge_atTop D,(tendsto_atStep hy ht).eventually_ge_atTop (2*(D+2)),
    hv.eventually_le_const hη,hl.eventually (eventually_slow s.sampleTest.power hβ one_pos)]
    with i hd hm hr hs v hh
  have hD : 0 ≤ D := le_max_left ..
  have he := Frame.Visit.codim_shift hν (hy i) (hy i).2.1 hs hD hd hm hC
    (fun z hz hz' hz'' => ha z hz ((le_max_right ..).trans hz') (hz''.trans hr))
    (s := v) (by rw [abs_of_nonneg hh.1]; linarith only [hh.2,hm,hD])
  rw [abs_of_nonneg hh.1,one_mul,← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [hh.2] : v+1 ≤ 2)) hC.le)
      (hy i).size_pos.le) hh.1)

def Calibrated (s : Scene hν hS hp) (G : Rig ν) (z : Sample) :=
  (∀ v ∈ Icc (0:ℝ) 1, |codim ν (z.j+v) - codim ν z.j| ≤ G.V.D*s.size z*v) ∧
    ∀ r : Rates, |(s.frame r z.L z.R z.j).correction 1 0 0| ≤ G.V.D*s.size z

theorem calibrate (s : Scene hν hS hp) :
    ∃ G : Rig ν, G.V.C = s.initial.g.cost ∧ s.Late (Calibrated s G) := by
  obtain ⟨J,hJ,hh⟩ := shift_control s
  obtain ⟨K,hK,η,hη,N,hh'⟩ := s.coefficients one_pos
  obtain ⟨G,hG,hd⟩ := rig hν s.initial.g.cost_pos.le (add_pos hJ hK).le
  have he : s.Late (fun z => ∀ r : Rates, ∀ t : ℝ, |t| ≤ s.depth z.L z.R z.j/2 →
      |(s.frame r z.L z.R z.j).coefficient 1 t| ≤ K*s.size z*exp (1*|t|)) :=
    ⟨N,η,hη,hh'⟩
  refine ⟨G,hG,((he.and hh).and (late (s.deep (Q := fun z => 0 < s.size z)
    (fun _ hy _ _ => Eventually.of_forall fun i => (hy i).size_pos)))).and (long s 0) |>.mono ?_⟩
  rintro z _ ⟨⟨⟨hc,ho⟩,hs⟩,hm₀⟩
  refine ⟨fun v hv => (ho _ hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by rw [hd]; linarith) hs.le) hv.1),fun r => ?_⟩
  have hm := hc r 0 (by rw [abs_zero]; exact div_nonneg hm₀ two_pos.le)
  rw [abs_zero,mul_zero,exp_zero,mul_one] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (by rw [hd]; linarith) hs.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end

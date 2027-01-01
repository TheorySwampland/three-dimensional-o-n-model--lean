module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Interface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Coefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the value and derivative of the reference coefficient on the interior half of a visit. The two estimates are uniform over the smoothing width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open Equator.Quiet.Profile.Insertion (Frame Rate Edge rate edge pricing)
open Source.Insertion (drift)
open Source.Representation.Wall (width δ μ)
variable {s : Schedule ν B} {n m k : ℕ} {J R V c : ℝ}

open Peak (Sample)
open Peak.Curvature
variable {o : Scene hν hS hp} {w : Window}


private theorem room (hγ : 0 < γ) (C : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ y : ℝ, |y| ≤ M/2 →
      C*(1+exp (γ/2)/(γ/2))*exp (2*(γ/2)*|y|) ≤ exp (2*(γ*M)) ∧
      C*exp (γ/2*(|y|+1)) ≤ exp (γ*M) := by
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ)).eventually_ge_atTop
      (C*(1+exp (γ/2)/(γ/2))),
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hγ))).eventually_ge_atTop C,
    eventually_ge_atTop (2:ℝ)] with M hc hc' hm y hy
  have h₁ := mul_le_mul_of_nonneg_left hy hγ.le
  have h₂ := mul_le_mul_of_nonneg_left hm hγ.le
  constructor
  · refine (mul_le_mul_of_nonneg_right (show _ ≤ exp (γ*M) from hc)
      (exp_pos (2*(γ/2)*|y|)).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [h₁,h₂,hγ]
  refine (mul_le_mul_of_nonneg_right (show C ≤ exp (γ/2*M) from hc')
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [h₁,h₂]

set_option maxHeartbeats 900000 in
theorem counted (o : Scene hν hS hp) (hγ : 0 < γ) :
    o.Deep fun z => ∀ r : Rates,
      Counted (o.frame r z.L z.R z.j) (o.depth z.L z.R z.j) (o.size z) γ := by
  have hξ : o.sampleTest.β + o.sampleTest.β < o.R.ξ := o.initial.space
  have hβ : o.sampleTest.β < 1 := by
    linarith only [o.sampleTest.power,hξ,o.R.reading.table.unit]
  obtain ⟨C,hC,η,hη,N,ha⟩ := Frame.Visit.control (E := o.sampleTest) hν o.R.hk
    o.R.rotation o.R.planes o.R.params o.R.fast o.R.small o.R.gain
    (zero_lt_one.trans_le (o.R.cost 2)) (o.R.all 2) o.R.reading.table o.R.window
    hξ o.initial.family inter_subset_right Source.Reference.test_bump
  apply o.deep
  intro z hz ht hv
  have hl : Tendsto (fun i => (z i).L) atTop atTop :=
    tendsto_atTop_mono (fun _ => min_le_left ..) ht
  let D := max 0 N
  have ht' := tendsto_atStep hz ht
  have hq := half_pos hγ
  filter_upwards [ht.eventually_ge_atTop D,ht'.eventually_ge_atTop (2*(D+2)),
    hv.eventually_le_const hη,hv.eventually_le_const hq,
    hl.eventually (Peak.eventually_slow o.sampleTest.power hβ hq),ht'.eventually (room hγ C)]
    with i hd hm hr hr' hs hi r y hy
  have hl' (w : Sample) (hw : Sample.Valid o.sampleTest w)
      (hw' : D ≤ w.depth) (hv' : w.ν ≤ (z i).ν) :=
    ha w hw ((le_max_right ..).trans hw') (hv'.trans hr)
  have hc := Frame.Visit.coefficient_shift hν (hz i) hr' hs (le_max_left ..)
    hd hm hC hl' hy ((o.window r (z i).L (z i).R (z i).j).v^2)
  have hh := Frame.Visit.shifted_derivative (hz i) hr' hs (le_max_left ..) hd hm hC hl' hy
  have hp' := (hz i).size_pos.le
  rw [show Sample.size o.sampleTest (z i) = o.size (z i) by rfl] at hc hh hp'
  refine ⟨hc.trans ?_,hh.trans ?_⟩
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (hi y hy).1 hp')
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (hi y hy).2 hp')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

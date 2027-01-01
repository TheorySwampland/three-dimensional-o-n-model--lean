module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The number of lattice steps across the smaller hole tends to infinity even after multiplication by its square in physical units. -/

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


namespace Model

theorem growth (Z : Model ν B L) (hb : 0 < b) (hc : 0 < c) (hd : 4*c ≤ b)
    (hs : b ≤ 1/8) :
    ∀ᶠ M : ℝ in atTop, ∀ F : Frame, M ≤ F.t → F.ρ = (exp (-b*M))^2 →
      Mesh Z F (exp (-b*M)) (exp (-c*M)) := by
  have hu := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)).const_mul
    (2*Z.base.P.U)
  rw [mul_zero] at hu
  have hv := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by linarith only [hs] : 0 < 1-2*b))
  filter_upwards [sizes Z.base.T hb hc hd,hu.eventually_le_const one_pos,
    hv.eventually_ge_atTop (Z.threshold:ℝ),eventually_ge_atTop (0:ℝ)]
    with M hS hU hV hM F hF hρ
  refine ⟨hM.trans hF,?_,hρ,exp_pos _,by rw [neg_mul]; exact hU,hS⟩
  rw [hρ,sq,← exp_add,← exp_add]
  refine le_trans (show (Z.threshold:ℝ) ≤ exp ((1-2*b)*M) from hV)
    (exp_le_exp.mpr ?_)
  linarith only [hF]

theorem power (hM : 0 ≤ M) (hs : b ≤ 1) (hq : 0 ≤ q)
    (hγ : q ≤ γ) : (exp (-b*M))^(-q) ≤ exp (γ*M) := by
  rw [← exp_mul,exp_le_exp]
  have hi := (mul_le_of_le_one_left hq hs).trans hγ
  linarith only [mul_le_mul_of_nonneg_right hi hM]

theorem shift (T : Rate ν) (C γ : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      |Frame.countUnit T C (exp (2*x)) γ 1| * exp x ≤ exp (4*x) := by
  let A := (T.trace C + T.noise C)*Equator.Quiet.Profile.Insertion.dyadicCost γ*(1:ℝ)^(-γ)
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (max |A| 2)]
    with x hx
  have hr : 1 ≤ exp x := le_trans one_le_two ((le_max_right ..).trans hx)
  have hh : exp (2*x) ≤ exp (3*x)/2 := by
    rw [le_div_iff₀ two_pos,show 3*x = 2*x+x by ring,exp_add]
    exact mul_le_mul_of_nonneg_left ((le_max_right ..).trans hx) (exp_pos _).le
  have he : |A| ≤ exp (2*x) :=
    ((le_max_left ..).trans hx).trans (by rw [two_mul,exp_add]; exact le_mul_of_one_le_right (exp_pos _).le hr)
  have hu : |Frame.countUnit T C (exp (2*x)) γ 1| ≤ exp (3*x) := by
    refine (abs_add_le A (exp (2*x))).trans ?_
    rw [abs_exp]
    linarith only [he,hh]
  exact (mul_le_mul_of_nonneg_right hu (exp_pos x).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

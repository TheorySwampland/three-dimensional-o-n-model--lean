module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
public import UniqueCFT.Conformal.Spectrum.Horizontal
public import UniqueCFT.Entropy.Notch.Seam
public import UniqueCFT.Geometry.Pulse.DevelopBasis
import UniqueCFT.Geometry.RayCut.Disk
import UniqueCFT.Entropy.Pulse.Develop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The commutant of a disk is covered by a slightly smaller
exterior. Generate its operators in small open patches and retain
enough room to move each patch inside a coordinate half-plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set Metric UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Geometry.Pulse (position plane develop continuous_time continuous_position
  position_plane time_plane exists_small_develop)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.Notch (Outer)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {N : Set ℂ → VonNeumannAlgebra H} {r : ℝ}

def patch (z : ℂ) (d : ℝ) : Set Point :=
  {q | |UniqueCFT.Geometry.Pulse.time q| + ‖position q - z‖ < d}

def innerRegion (r : ℝ) : Set (ℝ × ℂ) := {x | ‖x.2‖ < r/3 ∧ |x.1| < r/12}

theorem inner_open (r : ℝ) : IsOpen (innerRegion r) :=
  (isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_lt continuous_fst.abs continuous_const)

theorem patch_inside {z : ℂ} (hr : 0 < r) (hz : 3*r/4 < ‖z‖) :
    ∃ i : Fin 4, ∀ x ∈ innerRegion r, ∀ q ∈ patch z (r/32),
      q + place (-x) ∈ develop (side i (r/32)) := by
  have hh : ∃ i : Fin 4, r/2 < ![z.re,-z.re,z.im,-z.im] i := by
    by_contra! hn
    have h₀ : z.re ≤ r/2 := hn 0
    have h₁ : -z.re ≤ r/2 := hn 1
    have h₂ : z.im ≤ r/2 := hn 2
    have h₃ : -z.im ≤ r/2 := hn 3
    have he : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁),
      mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃),sq_pos_of_pos hr]
  obtain ⟨i,hi⟩ := hh
  refine ⟨i,?_⟩
  rintro x ⟨hx,ht⟩ q hq
  change |UniqueCFT.Geometry.Pulse.time q| + ‖position q - z‖ < r/32 at hq
  refine develop_norm fun y hy => ?_
  rw [time_place,position_place,Prod.fst_neg,Prod.snd_neg] at hy
  have hd : ‖y-z‖ < r/2 - r/32 := by
    have h := abs_add_le (UniqueCFT.Geometry.Pulse.time q) (-x.1)
    rw [abs_neg] at h
    have h₁ := norm_add_le (y-(position q + -x.2)) (position q-z)
    have h₂ := norm_add_le (y-(position q + -x.2)+(position q-z)) (-x.2)
    rw [show y-(position q + -x.2)+(position q-z)+ -x.2 = y-z by abel,norm_neg] at h₂
    linarith
  have h₁ := (Complex.abs_re_le_norm (y-z)).trans_lt hd
  have h₂ := (Complex.abs_im_le_norm (y-z)).trans_lt hd
  rw [Complex.sub_re,abs_lt] at h₁
  rw [Complex.sub_im,abs_lt] at h₂
  fin_cases i
  · change r/2 < z.re at hi
    change r/32 < y.re
    linarith
  · change r/2 < -z.re at hi
    change r/32 < -y.re
    linarith
  · change r/2 < z.im at hi
    change r/32 < y.im
    linarith
  change r/2 < -z.im at hi
  change r/32 < -y.im
  linarith

theorem reach (S : Axis.Dilation.Space G T V)
    (hplane : ∀ D, IsOpen D → planeNet G.net D = N D) (hN : Generated N)
    (ho : Outer N) (hr : 0 < r) {F : orbit (time (travel T)) →ₗ[ℂ] H}
    (hg : ∀ z : ℂ, 3*r/4 < ‖z‖ →
      smooth (time (travel T)) (G.net.alg (patch z (r/32))) ≤ algebra F) :
    (G.net.alg (near r)).commutant ≤ generated F := by
  have hh := ho (A := closedBall (0:ℂ) (3*r/4)) (B := ball 0 r) isBounded_closedBall
    isOpen_ball (nonempty_ball.mpr hr)
    (by rw [isClosed_closedBall.closure_eq]; exact closedBall_subset_ball (by linarith))
  have he : near r = UniqueCFT.Geometry.Pulse.disk r := by
    ext q
    rw [UniqueCFT.Geometry.RayCut.mem_disk_norm hr]
    simp only [near,mem_ofPred_eq,add_comm]
  rw [isClosed_closedBall.closure_eq,← hplane _ isOpen_ball,planeNet_open G.net isOpen_ball,
    UniqueCFT.Entropy.Pulse.develop_ball,← he] at hh
  refine (UniqueCFT.Entropy.PulseWord.Algebra.anti hh).trans ?_
  rw [VonNeumannAlgebra.commutant_commutant]
  apply hN.generate _ _ isClosed_closedBall.isOpen_compl
  intro z hz
  rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at hz
  have hopen : IsOpen (patch z (r/64)) :=
    isOpen_lt (continuous_time.abs.add (continuous_position.sub continuous_const).norm) continuous_const
  have hmem : plane z ∈ patch z (r/64) := by
    simp only [patch,mem_ofPred_eq,time_plane,position_plane,abs_zero,sub_self,norm_zero,add_zero]
    positivity
  obtain ⟨d,hd,hd'⟩ := exists_small_develop hopen hmem
  refine ⟨ball z d,isOpen_ball,mem_ball_self hd,?_⟩
  rw [← hplane _ isOpen_ball,planeNet_open G.net isOpen_ball]
  intro X hX
  refine generated_of_smooth (travel_shift T).time_group (travel_shift T).time_strong
    ?_ (hg z hz)
  filter_upwards [Ioo_mem_nhds (by linarith : -(r/64) < 0) (by positivity : 0 < r/64)] with t ht
  refine space_move S (t,0) (fun q hq => ?_) hX
  have hq' : |UniqueCFT.Geometry.Pulse.time q| + ‖position q - z‖ < r/64 := hd' hq
  rw [patch,mem_ofPred_eq,time_place,position_place,add_zero]
  linarith only [hq',abs_lt.mpr ht,abs_add_le (UniqueCFT.Geometry.Pulse.time q) t]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end

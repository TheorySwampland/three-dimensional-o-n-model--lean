module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Pulses
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Path
import UniqueCFT.Entropy.Planar.Development
import UniqueCFT.Conformal.WordVacuum
import UniqueCFT.Conformal.Modular.Table.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Opposite

/-! Exact physical spacetime laws from the contact and strip
comparison on a set of full logarithmic measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Source

open MeasureTheory Real Set Metric
open Equator.Loop.Time.Lower
open Equator.Rigid.Special.Axis.Margin (rotations)
open Equator.Rigid.Special.Axis.Turn (rotate_pi)
open Equator.Rigid.Special.Axis.MagneticNet (ae_radius)
open Equator.Rigid.Special.Axis.MagneticNet.Ray (opening_of_unit rays_of_unit)
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector UniqueCFT.Geometry.Pulse
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Sector
open UniqueCFT.Entropy.Sweep (CircleCover)
open UniqueCFT.Entropy.Pulse (CompactTests planeNet compactTests_disk)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable Vacuum)
open UniqueCFT.Geometry.Sector.Wing (turn armAlg open_dev causal_dev)
open UniqueCFT.Modular.Table (translate_eq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} (q : Surface.Source G)

include q

private theorem opening_turn (r : ℝ) :
    ∃ u : Motion H, u G.vacuum = G.vacuum ∧
      ∀ O, IsOpen O → conjugate u (G.net.alg O) = G.net.alg (turn r '' O) := by
  obtain ⟨U,hU,hR⟩ := rotations q.motion q.reflect
  let a : Point := (-r,0,r)
  let A := UniqueCFT.Modular.Table.translation q.translation a
  refine ⟨A * U Real.pi,?_,fun O ho => ?_⟩
  · change q.translation.op a (U Real.pi G.vacuum) = G.vacuum
    rw [hU,q.vacuum]
  rw [conjugate_mul,hR _ O ho,translate_eq q.covariant,image_image,rotate_pi]
  have he (p : Point) : halfTurn p + a = turn r p := by
    ext <;> simp [a,halfTurn,turn,sub_eq_add_neg,add_comm]
  simp_rw [he]

private theorem circle (r : ℝ) : CircleCover (planeNet G.net) r := by
  by_cases hr : 0 < r
  · exact q.circles r hr
  intro D hD hb c A hA
  have hs : sphere c r ⊆ sphere (c+1) 1 := by
    rcases (le_of_not_gt hr).lt_or_eq with hn | hr0
    · rw [sphere_eq_empty_of_neg hn]
      exact empty_subset _
    rw [hr0,sphere_zero,singleton_subset_iff,mem_sphere,dist_eq_norm,
      sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,norm_one]
  exact q.circles 1 one_pos D hD hb (c+1) A fun x hx => hA x ⟨hx.1,fun hy => hx.2 (hs hy)⟩

variable [TopologicalSpace.SeparableSpace H]

private theorem constant_tests {r : ℝ} (hr : 0 < r)
    (L : ℝ) (hL : 0 < L) (k : ℝ) (hk : r * |k| < 1) (i : Bool) :
    Nonempty (CompactTests G.net (constantArm r L k i)) := by
  exact Scale.arm_tests (S := q.motion.system) q.unit G.locality q.planar q.rigid
    q.horizontal q.propagate (b := fun a => k*a) (c := fun a => k*a^2)
    hr hL.le (abs_nonneg _) ((mul_comm _ _).trans_lt hk)
    (fun a => by
      convert ((hasDerivAt_id' a).pow 2).const_mul k using 1
      ring)
    (fun x y => by rw [← mul_sub,abs_mul]) (by simp) (by simp) i

private theorem wing (r : ℝ) (f : Slice) {F : Profile} (hF : Fits 1 1 0 F) (i : Bool) :
    Approximable (armAlg G.net r f F i) := by
  obtain ⟨A⟩ := Scale.slice_tests (S := q.motion.system)
    q.unit G.locality q.planar q.rigid q.horizontal q.propagate
    (open_dev f (Wing.open_side r hF.continuous i)) f
    (fun _ hx _ hy hn => causal_dev hx hy hn)
  exact ⟨A.seq,A.matrices⟩

theorem spacetime (h : ∀ᵐ s : ℝ, ∃ z, Balance (Scale.ground G s) z) :
    Nonempty (Spacetime G) := by
  have v : Vacuum G.vacuum := UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit
  obtain ⟨U,hU,hR⟩ := rotations q.motion q.reflect
  have hs := q.saturated h
  refine ⟨q.motion,?_,q.propagate,
    rays_of_unit q.covariant q.motion q.cut v q.planar q.reflect (hs.mono fun _ h => h.2),
    U,hU,hR⟩
  exact diskLaw_of_arms v q.propagate q.covariant q.vacuum q.circle
    (fun r => compactTests_disk q.planar r) q.opening_turn (fun r f _ => q.wing r f)
    (ae_radius (hs.mono fun s hs => opening_of_unit hs.1 (q.constant_tests (exp_pos s))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Source

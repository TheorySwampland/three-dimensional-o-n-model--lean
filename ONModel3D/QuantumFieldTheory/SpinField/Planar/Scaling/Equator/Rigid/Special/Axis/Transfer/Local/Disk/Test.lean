module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
public import UniqueCFT.Entropy.Sector.Wing
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Path
import UniqueCFT.Entropy.Planar.Development

/-! Compact tests for the central disk, both developed wings, and the
constant-speed arms of the same physical net. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Sector.Wing
open UniqueCFT.Modular.Inclusion UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open Loop.Time

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index}
    (q : Lower.Source G t V)

include q

theorem disk_tests (r : ℝ) : Nonempty (CompactTests G.net (disk r)) :=
  compactTests_disk q.planar r

theorem wing_approximable (r : ℝ) (f : Slice) {F : Profile} (hF : Fits 1 1 0 F) (i : Bool) :
    Approximable (armAlg G.net r f F i) := by
  obtain ⟨A⟩ := Lower.Scale.slice_tests (S := q.motion.system)
    q.unit G.locality q.planar q.rigid q.horizontal q.propagate
    (open_dev f (open_side r hF.continuous i)) f
    (fun _ hx _ hy hn => causal_dev hx hy hn)
  exact ⟨A.seq, A.matrices⟩

theorem constant_arm_tests {r : ℝ} (hr : 0 < r) :
    ∀ L : ℝ, 0 < L → ∀ k : ℝ, r * |k| < 1 → ∀ i,
      Nonempty (CompactTests G.net (constantArm r L k i)) := by
  intro L hL k hk i
  exact Lower.Scale.arm_tests (S := q.motion.system) q.unit G.locality
    q.planar q.rigid q.horizontal q.propagate (b := fun a => k*a) (c := fun a => k*a^2)
    hr hL.le (abs_nonneg _) ((mul_comm _ _).trans_lt hk)
    (fun a => by
      convert ((hasDerivAt_id' a).pow 2).const_mul k using 1
      ring)
    (fun x y => by rw [← mul_sub, abs_mul]) (by simp) (by simp) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end

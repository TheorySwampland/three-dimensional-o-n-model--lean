module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Ratio
public import UniqueCFT.Conformal.Modular.Inclusion.Profile
import Mathlib.Tactic.Linarith

/-! A signed parabolic parameter at any null origin. The negative
parameters are commutants of reflected regions, so the same ambient
vector is used for both sides of the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Sector Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} (K : Kinematics G) (H : Shift G) {s T a : ℝ}

def side (s a : ℝ) := shiftedCut (G.net.cut 0) K.system.cone (H.op s) a

theorem base_path :
    ReflectedPath G.base (G.net.cut (quad 1)) K.system.cone :=
  K.route (Allowed.parabolic one_pos 0 0)

theorem side_standard (s a : ℝ) : StandardAt (side K H s a) G.vacuum :=
  shifted_standard (base_path K).path (H.vacuum s) G.base a

theorem positive_cut (ha : 0 < a) :
    conjugate (K.system.cone a) (G.net.cut 0) = G.net.cut (quad a) := by
  have h := (K.system.cone_path ha).move
  simp only [Flow.scale, mul_one] at h
  exact h

theorem positive_side (ha : 0 < a) (s : ℝ) :
    side K H s a = G.net.alg (shifted (s,0,0) (region (quad a))) := by
  rw [side, shiftedCut, positive_cut K ha, Net.cut, H.image _ _ (isOpen_region _)]

theorem constant_side (hs : 0 < s) :
    side K H s s⁻¹ = G.net.alg (cone (const s⁻¹)) := by
  rw [positive_side K H (inv_pos.mpr hs), cone_const (inv_pos.mpr hs), inv_inv]

theorem negative_side (ha : 0 < a) (s : ℝ) :
    side K H s (-a) = (G.net.alg (oppositeCut s a)).commutant := by
  have hv := (base_path K).reverse a
  have hm : (mirror G.base).image (G.net.cut 0) = (G.net.cut 0).commutant :=
    conjugation_image G.base.1 G.base.2
  have hd : (mirror G.base).image (G.net.cut (quad a)) =
      G.net.alg (reflect ⁻¹' region (quad a)) :=
    K.mirror_image _ (isOpen_region _)
  rw [positive_cut K ha, hd, hm, ← conjugate_commutant] at hv
  have hi := congrArg VonNeumannAlgebra.commutant hv
  rw [VonNeumannAlgebra.commutant_commutant] at hi
  have ho : IsOpen (reflect ⁻¹' region (quad a)) :=
    (isOpen_region _).preimage (by unfold reflect; fun_prop)
  rw [side, shiftedCut, ← hi, ← conjugate_commutant, H.image s _ ho]
  rfl

theorem side_zero (s : ℝ) : side K H s 0 = G.net.alg (wedge s 0 0) := by
  rw [side, shiftedCut, Flow.zero, conjugate_one, H.base]

theorem side_anti (s : ℝ) : Antitone (side K H s) := by
  intro a b hab
  rcases hab.eq_or_lt with h | h
  · exact h ▸ le_rfl
  rw [show b = a + (b-a) by linarith, side, side, shiftedCut,
    shiftedCut, Flow.add, conjugate_mul, positive_cut K (sub_pos.mpr h)]
  refine conjugate_mono _ (conjugate_mono _ (G.net.cut_anti ?_))
  intro y
  rw [Pi.zero_apply,quad_apply]
  exact mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _)

theorem negative_compare (hT : 0 < T) (hs : 0 < s) (hst : s ≤ T) :
    side K H s (-(2*T)⁻¹) ≤ side K H T (-T⁻¹) := by
  rw [negative_side K H (inv_pos.mpr (mul_pos two_pos hT)), negative_side K H (inv_pos.mpr hT)]
  intro B hB
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
    VonNeumannAlgebra.mem_commutant_iff.mp hB A (G.net.mono (opposite_le hT hs hst) hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
end

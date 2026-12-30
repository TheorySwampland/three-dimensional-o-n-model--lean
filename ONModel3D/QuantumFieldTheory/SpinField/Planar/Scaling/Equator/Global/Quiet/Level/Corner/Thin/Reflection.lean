module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Shadow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Change
public import UniqueCFT.Conformal.Pressure.ThinFrame

/-! Reflection of a planar window by the conjugation of the straight
cut. This places the aperture estimate on either side of the line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set
open Arm.Slot.Step.Jump
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open PulseWord.Algebra
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a w W h r c : ℝ} {A B : Set ℂ}

theorem strip_positive (a h : ℝ) : strip a 0 h = rectangle (-a) a h := by
  ext z
  simp [strip,rectangle,abs_lt]

theorem strip_negative (a h : ℝ) : strip a (-h) 0 = Flat.bottom a h := by
  ext z
  constructor
  · rintro ⟨hx,hy,hz⟩
    exact ⟨⟨hx,by rw [abs_of_neg hz]; exact neg_lt.mp hy⟩,hz⟩
  · rintro ⟨⟨hx,hy⟩,hz⟩
    exact ⟨hx,(abs_lt.mp hy).1,hz⟩

theorem strip_bounded (a l u : ℝ) : Bornology.IsBounded (strip a l u) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨a + max (-l) u,fun z hz => ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1.le (abs_le.mpr ?_))
  exact ⟨(neg_le_neg (le_max_left _ _)).trans (by rw [neg_neg]; exact hz.2.1.le),
    hz.2.2.le.trans (le_max_right _ _)⟩

theorem reflected_window (K : Kinematics G) (ha : IsOpen A) :
    (mirror G.base).image (planeNet G.net A) = planeNet G.net (conj ⁻¹' A) := by
  rw [planeNet_open _ ha,K.mirror_image _ (isOpen_develop ha),
    planeNet_open _ (ha.preimage Complex.continuous_conj)]
  refine congrArg G.net.alg ?_
  have hc (p : Point) (z : ℂ) : z ∈ shadow (reflect p) ↔ conj z ∈ shadow p := by
    rw [mem_shadow,mem_shadow,← reflect_spacelike p,show reflect (plane (conj z)) = plane z by
      simp [reflect,plane]]
  ext p
  constructor
  · intro hp z hz
    exact hp ((hc p _).mpr (by rwa [starRingEnd_self_apply]))
  · intro hp z hz
    have h : conj (conj z) ∈ A := hp ((hc p _).mp hz)
    rwa [starRingEnd_self_apply] at h

theorem reflected_strip (K : Kinematics G) (a l u : ℝ) :
    (mirror G.base).image (planeNet G.net (strip a l u)) =
      planeNet G.net (strip a (-u) (-l)) := by
  rw [reflected_window K (strip_open _ _ _)]
  refine congrArg (planeNet G.net) ?_
  ext z
  simp only [mem_preimage, strip,mem_ofPred_eq,Complex.conj_re,Complex.conj_im]
  exact and_congr Iff.rfl ⟨fun h => ⟨neg_lt.mp h.2,lt_neg.mp h.1⟩,
    fun h => ⟨lt_neg.mp h.2,neg_lt.mp h.1⟩⟩

theorem reflected_fee (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1) (w W h : ℝ) :
    chargeAt G.vacuum (planeNet G.net (strip W 0 W))
      (planeNet G.net (strip W (-W) 0)).commutant (planeNet G.net (strip w (-h) 0)) =
        fee G w W h := by
  have hv : (mirror G.base).act G.vacuum = G.vacuum :=
    modularConjugation_vacuum G.base.1 G.base.2
  rw [fee,← strip_negative,← strip_positive,← strip_positive,
    ← (mirror G.base).charge_eq hΩ (planeNet G.net (strip W (-W) 0)) _ _,hv,
    (mirror G.base).image_commutant,reflected_strip K,reflected_strip K,reflected_strip K,
    neg_zero,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

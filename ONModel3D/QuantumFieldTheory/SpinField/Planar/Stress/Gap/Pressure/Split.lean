module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Density

/-!
# Gluing through a common set of sites

The two readings have disjoint supports after deleting the interface.
Pinning their common coordinates gives the exact product decomposition
needed to recover their integral on the joined graph.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge MeasureTheory
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles)

variable {V : Type} {S L H : Finset V} {A B F : Reading V}

theorem Supported.mono (h : Supported S A) (hs : S ⊆ L) : Supported L A :=
  fun z w e => h z w (fun i hi => e i (hs hi))

variable [Fintype V]

theorem Supported.normalized (h : Supported S A) : Supported S (Pressure.normalized A) :=
  fun z w e => congrArg (· / mass A) (h z w e)

theorem Supported.signedLaw (h : Supported S A) (hf : Supported S F) :
    Supported S (Pressure.signedLaw A F) :=
  fun z w e => congrArg (· / mass A) (congrArg₂ (· * ·) (hf z w e) (h z w e))

variable [DecidableEq V]

theorem join_eq_pinned (S : Finset V) (hA : Continuous A) (hB : Continuous B) :
    join S A B = ∫ z, pinned S A z * pinned S B z ∂XY.product V :=
  (Twist.integral_pinned S hB (Twist.continuous_pinned S hA)
    (fun _ _ e => Twist.pinned_congr S A e)).symm

omit [Fintype V] in
private theorem fixed_support (h : Supported L A) (S : Finset V) (a : Angles V) :
    Supported (L \ S) (fun z => A (fixAngles S a z)) := by
  intro z w e
  refine h _ _ fun i hi => ?_
  by_cases hs : i ∈ S
  · simp only [fixAngles, ite_eq_left hs]
  · simp only [fixAngles, ite_eq_right hs, e i (Finset.mem_sdiff.mpr ⟨hi,hs⟩)]

theorem join_eq_integral (hd : Disjoint (L \ S) (H \ S))
    (hA : Continuous A) (hB : Continuous B) (ha : Supported L A) (hb : Supported H B) :
    join S A B = ∫ z, A z * B z ∂XY.product V := by
  rw [join_eq_pinned S hA hB, ← Twist.integral_pinned_one (W := fun z => A z * B z) S (hA.mul hB)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have hc := ((Twist.continuous_fixAngles S).comp
    ((continuous_const (y := a)).prodMk continuous_id))
  exact (Twist.integral_independent hd (hA.comp hc) (hB.comp hc)
    (fixed_support ha S a) (fixed_support hb S a)).symm

theorem join_normalized (hd : Disjoint (L \ S) (H \ S)) (hA : Continuous A)
    (hB : Continuous B) (ha : Supported L A) (hb : Supported H B) :
    join S (normalized A) (normalized B) = mass (A * B) / (mass A * mass B) := by
  rw [join_eq_integral hd (continuous_normalized hA) (continuous_normalized hB)
    ha.normalized hb.normalized]
  simp only [normalized, div_mul_div_comm, integral_div]
  rfl

theorem join_signedLaw {G : Reading V} (hd : Disjoint (L \ S) (H \ S)) (hA : Ferro A)
    (hB : Ferro B) (ha : Supported L A) (hb : Supported H B)
    (hF : Continuous F) (hG : Continuous G) (hf : Supported L F) (hg : Supported H G) :
    join S (signedLaw A F) (signedLaw B G) =
      Twist.average (A * B) (F * G) * join S (normalized A) (normalized B) := by
  rw [join_eq_integral hd (continuous_signedLaw hA.continuous hF)
    (continuous_signedLaw hB.continuous hG) (ha.signedLaw hf) (hb.signedLaw hg),
    join_normalized hd hA.continuous hB.continuous ha hb]
  have he (z) : signedLaw A F z * signedLaw B G z =
      ((F * G) z * (A * B) z) / (mass A * mass B) := by
    rw [signedLaw, signedLaw, div_mul_div_comm, mul_mul_mul_comm]
    rfl
  simp only [he, integral_div]
  have hm : (∫ z, (A * B) z ∂XY.product V) = mass (A * B) := rfl
  rw [Twist.average, hm, ← mul_div_assoc, div_mul_cancel₀ _ (hA.mul hB).mass_pos.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end

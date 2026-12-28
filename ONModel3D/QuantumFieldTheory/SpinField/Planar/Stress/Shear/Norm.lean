module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Positivity

/-! For the stress obtained from the magnetic pair the preceding
finite-width estimate is sharp. Its infimum is the shear coefficient B. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry ScalarStressKernel Insertion.Radial Conservation
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ B : ℝ}

private def mirrored : Tensor := frame * polarization .shear * frame.transpose

private theorem mirrored_trace : mirrored.trace = 0 := by
  rw [mirrored, Matrix.trace_mul_comm, ← Matrix.mul_assoc, frame_orthogonal,
    Matrix.one_mul, polarization_trace]

private theorem mirror_pair :
    reflectedPair axisTime (polarization .shear) mirrored = 1 / 2 := by
  have hr : reflection axisTime = frame := rfl
  change contraction (polarization .shear) (reflection axisTime * mirrored *
    (reflection axisTime).transpose) = _
  rw [hr]
  have he : frame * mirrored * frame.transpose = polarization .shear :=
    Sum.inr.inj (show Sum.inr (α := Fin 2) (frame * mirrored * frame.transpose) =
      .inr (polarization .shear) from transform_twice (.inr (polarization .shear)))
  rw [he]
  exact polarization_norm .shear

private theorem probe_self (hc : G.IsConformal (fun _ => Δ)) :
    reflectedPairing G probe probe =
      G 2 ![.inr (polarization .shear), .inr mirrored] ![0, axisTime] := by
  have hd : -center ≠ center := by
    intro he
    have ht := congrFun he 0
    norm_num [center_time] at ht
  let l : Fin 2 → Fin 2 ⊕ Tensor := ![.inr (polarization .shear), .inr mirrored]
  have h := (hc.primary 2 l _ (injective_two hd)).1 1 center 1 (by simp) one_pos
  have hl : transform (1 : Tensor) ∘ l = l := by
    funext i
    fin_cases i <;> simp [l, transform]
  have hx : (fun i => (1 : ℝ) • (1 : Tensor).mulVec (![-center, center] i) + center) =
      ![0, axisTime] := by
    have he : center + center = axisTime := by
      rw [center, ← add_smul, add_halves, one_smul]
    funext i
    fin_cases i <;> simp [he]
  rw [hl, hx, Real.one_rpow, one_mul] at h
  refine Eq.trans ?_ h.symm
  change G (1 + 1) (Fin.append (transform frame ∘ probe.label) probe.label)
    (Fin.append (fun i => frame.mulVec (probe.point i)) probe.point) = _
  erw [probe_label, probe_point]
  congr 1
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem probeNorm_eq (hc : G.IsConformal (fun _ => Δ)) (ht : HasStressThreePoint G Δ)
    (hs : HasPointSplitting G Δ B) : probeNorm G = stressCoefficient Δ B := by
  have hn : axisTime ≠ 0 := fun h => (one_ne_zero : (1 : ℝ) ≠ 0)
    (axisTime_zero.symm.trans (congrFun h 0))
  rw [probeNorm, probe_self hc,
    twoPoint_of_splitting hc ht hs axisTime hn _ _ (polarization_symm .shear)
      (polarization_trace .shear) mirrored_trace, mirror_pair, radius_axisTime]
  ring

/-- The limiting shear is a lower bound at every finite radius in the
unit ball, using precisely the norm of the split stress. -/
theorem coefficient_le (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (ht : HasStressThreePoint G Δ) (hs : HasPointSplitting G Δ B)
    {h : ℝ} (hh : 0 < h) (h1 : h < 1) : B ≤ shearSquare P Δ h := by
  apply le_of_mul_le_mul_left _ (probeNorm_pos hΔ hc ht)
  apply le_trans _ (probe_lower hc hm ht hh h1)
  have hb := positive_of_splitting hΔ hc hs ht
  apply le_of_eq
  rw [probeNorm_eq hc ht hs, stressCoefficient]
  field_simp
  ring

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

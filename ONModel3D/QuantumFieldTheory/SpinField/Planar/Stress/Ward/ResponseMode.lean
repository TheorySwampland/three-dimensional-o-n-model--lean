module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Special

/-! The surviving part of an exterior translation is twice the rotation
charge plus twice the centered dilation in the matching direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n}

theorem weighted_physical (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (i : Fin 2) (l : Fin n → Fin 2) (x : Config 2 n) (a b : Fin 3) :
    flux (weighted (physical G Δ i l x b) a) =
      radialFactor Δ x * affine G (Fin.cons i l) 0 a b 4 (Fin.cons 0 (inversion ∘ x)) := by
  rw [flux, affine_origin, mul_neg, ← integral_const_mul]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp only [weighted, physical_eq, normal, mask, traction, Fin.cons_zero, axis,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem physical_translation (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (i : Fin 2) (l : Fin n → Fin 2) (x : Config 2 n) (b : Fin 3) :
    flux (physical G Δ i l x b) =
      radialFactor Δ x * translation G (Fin.cons i l) 0 b 4 (Fin.cons 0 (inversion ∘ x)) := by
  rw [flux, translation, mode, mul_neg, ← integral_const_mul]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp only [physical_eq, normal, mask, traction, Fin.cons_zero, axis, mul_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem traceColumn_flux {C : Fin 3 → Column} (hc : ∀ t, Admissible (C t)) :
    flux (traceColumn C) = ∑ t, flux (weighted (C t) t) := by
  have he (u : Point 2) : ∑ a, normal a u * traceColumn C a u =
      ∑ t, ∑ a, normal a u * weighted (C t) t a u := by
    simp only [traceColumn, weighted, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [flux, he, Finset.sum_neg_distrib]
  rw [integral_finsetSum _ fun t _ => (weighted_admissible (hc t) t).integrable]

theorem special_flux {C : Fin 3 → Column} (hc : ∀ t, Admissible (C t)) (b j : Fin 3) :
    flux (specialColumn C b j) =
      2 * (flux (weighted (C b) j) - flux (weighted (C j) b) +
        (if b = j then 1 else 0) * ∑ t, flux (weighted (C t) t)) := by
  have hb := weighted_admissible (hc b) j
  have hj := weighted_admissible (hc j) b
  have ht : Admissible (fun a z => (if b = j then (1:ℝ) else 0) * traceColumn C a z) :=
    (traceColumn_admissible hc).scale continuous_const
  unfold specialColumn
  rw [flux_const, flux_add (hb.sub hj) ht,
    flux_sub hb hj, flux_const, traceColumn_flux hc]

theorem charge_response (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b j : Fin 3) :
    ⟪chargeState hg i b, P G Δ l x j⟫_ℝ =
      2 * radialFactor Δ x *
        (rotation G (Fin.cons i l) 0 j b 4 (Fin.cons 0 (inversion ∘ x)) +
          (if b = j then 1 else 0) *
            dilation G (Fin.cons i l) 0 4 (Fin.cons 0 (inversion ∘ x))) := by
  rw [charge_special hg i l hx, special_flux (fun t => (physical_regular hg i l hx t).admissible)]
  simp only [weighted_physical, ← Finset.mul_sum, rotation, dilation]
  ring

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

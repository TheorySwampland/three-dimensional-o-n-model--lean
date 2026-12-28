module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Pair

/-! Move the marked three-spin packet to its physical shell by radial dilation.
The extra magnetic dimension at the marked point appears explicitly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

theorem packet_inner (hc : G.IsConformal (fun _ => Δ))
    (h : ∀ d : Index, Good (triple z (q • dir d)))
    (A : Tensor) (i : Fin 2) (b : Word) :
    ⟪packet G Δ B q A i z, vector G Δ b⟫_ℝ =
      (b.scale Δ)⁻¹ * splitStress G Δ B q A 0 (.inl ∘ Fin.cons i b.label) (Fin.cons z b.outer) := by
  simp only [packet, sum_inner, real_inner_smul_left,
    Fintype.sum_prod_type, coefficient, Radial.amplitude, color, dir, splitStress,
    Fin.comp_cons, zero_add, zero_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun a _ => ?_
  have he := triple_inner hc (h (k,s,a)) i a b
  simp only [spin, dir, Fin.comp_cons] at he
  rw [he]
  ring

private theorem flow_triple (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) {d : Index} (hz : Good (triple z (q • dir d))) (i : Fin 2) :
    flow G Δ t (state G Δ (labels i (color d)) (triple z (q • dir d))) =
      energy Δ 3 t • state G Δ (labels i (color d)) (triple (t • z) ((t*q) • dir d)) := by
  have he : t • triple z (q • dir d) = triple (t • z) ((t*q) • dir d) := by
    funext j
    fin_cases j <;> simp [triple, smul_neg, smul_smul]
  rw [← he, state, dite_eq_left hz]
  exact flow_vector hc hb ht (hz.word (labels i (color d)))

theorem flow_packet (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hz : Shell z) (hq : 0 < q) (hq' : q < 1/16)
    (A : Tensor) (i : Fin 2) :
    flow G Δ t (packet G Δ B q A i z) =
      t ^ (Δ+3) • packet G Δ B (t*q) A i (t • z) := by
  have he : t ^ (Δ+3) * t ^ (2*Δ-3) = energy Δ 3 t := by
    rw [← Real.rpow_add ht.1, energy_eq Δ 3 ht.1]
    congr 1
    push_cast
    ring
  rw [packet, packet, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, flow_triple hc hb ht (triple_good hz hq hq' d), smul_smul, smul_smul,
    coefficient, coefficient, amplitude_mul Δ B ht.1 hq, ← he]
  congr 1
  ring

theorem flow_packet_inner (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hz : Shell z) (hq : 0 < q) (hq' : q < 1/16)
    (A : Tensor) (i : Fin 2) (b : Word) :
    ⟪flow G Δ t (packet G Δ B q A i z), vector G Δ b⟫_ℝ =
      t ^ (Δ+3) * ((b.scale Δ)⁻¹ *
        splitStress G Δ B (t*q) A 0 (.inl ∘ Fin.cons i b.label) (Fin.cons (t • z) b.outer)) := by
  rw [flow_packet hc hb ht hz hq hq', real_inner_smul_left]
  refine congrArg (t ^ (Δ+3) * ·) (packet_inner hc (fun d => ?_) A i b)
  have he : t • triple z (q • dir d) = triple (t • z) ((t*q) • dir d) := by
    funext j
    fin_cases j <;> simp [triple, smul_neg, smul_smul]
  rw [← he]
  exact (triple_good hz hq hq' d).shrink ht.1 ht.2

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

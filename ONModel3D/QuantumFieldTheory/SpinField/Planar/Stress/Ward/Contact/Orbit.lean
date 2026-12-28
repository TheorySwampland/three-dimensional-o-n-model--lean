module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Pair

/-! The sum over the four positions of the marked spin transforms
with eigenvalue −1 under a quarter turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

def rotate (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (k : Fin 3) :=
  turn G Δ (axes k).1 (axes k).2 (Real.pi/2)

private theorem turn_triple (hc : G.IsConformal (fun _ => Δ)) (hz : Shell z)
    (hq : 0 < q) (hq' : q < 1/16) (k : Fin 3) (i : Fin 2) (d : Index) :
    rotate G Δ k (state G Δ (labels i (color d)) (triple z (q • dir d))) =
      state G Δ (labels i (color (faceOrder k d)))
        (triple (quarter k z) (q • dir (faceOrder k d))) := by
  have he : quarter k ∘ triple z (q • dir d) =
      triple (quarter k z) (q • quarter k (dir d)) := by
    funext j
    fin_cases j <;>
      simp [triple, quarter, ← plane_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul]
  rw [rotate, turn_state hc (mode_swap k) _ _ (triple_good hz hq hq' d), faceOrder_color]
  erw [he]
  rcases faceOrder_dir k d with hw | hw
  · rw [hw]
  · rw [hw, smul_neg]
    exact triple_reverse hc (triple_good (hz.quarter k) hq hq' (faceOrder k d)) _ _

theorem rotate_packet (hc : G.IsConformal (fun _ => Δ)) (hz : Shell z)
    (hq : 0 < q) (hq' : q < 1/16) (a : Mode) (i : Fin 2) :
    rotate G Δ a.1 (packet G Δ B q (mode a) i z) =
      -packet G Δ B q (mode a) i (quarter a.1 z) := by
  rw [packet, packet, map_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (faceOrder a.1) _ _ fun d => ?_
  rw [map_smul, turn_triple hc hz hq hq', faceOrder_weight, neg_smul, neg_neg]

theorem quarter_four (k : Fin 3) (z : Point 2) :
    quarter k (quarter k (quarter k (quarter k z))) = z := by
  unfold quarter
  rw [← plane_add (mode_swap k), ← plane_add (mode_swap k), ← plane_add (mode_swap k),
    show Real.pi/2 + Real.pi/2 + Real.pi/2 + Real.pi/2 = 2*Real.pi by ring]
  simp [plane]

def orbitSum {V : Type*} [Add V] (k : Fin 3) (f : Point 2 → V) (z : Point 2) : V :=
  f z + f (quarter k z) + f (quarter k (quarter k z)) +
    f (quarter k (quarter k (quarter k z)))

theorem rotate_orbitSum (hc : G.IsConformal (fun _ => Δ)) (hz : Shell z)
    (hq : 0 < q) (hq' : q < 1/16) (a : Mode) (i : Fin 2) :
    rotate G Δ a.1 (orbitSum a.1 (packet G Δ B q (mode a) i) z) =
      -orbitSum a.1 (packet G Δ B q (mode a) i) z := by
  have h₁ := hz.quarter a.1
  have h₂ := h₁.quarter a.1
  have h₃ := h₂.quarter a.1
  rw [orbitSum, map_add, map_add, map_add, rotate_packet hc hz hq hq',
    rotate_packet hc h₁ hq hq', rotate_packet hc h₂ hq hq', rotate_packet hc h₃ hq hq',
    quarter_four]
  abel

theorem norm_orbitSum {V : Type*} [NormedAddCommGroup V] {f : Point 2 → V}
    {C : ℝ} (hf : ∀ z, Shell z → ‖f z‖ ≤ C) (k : Fin 3) (hz : Shell z) :
    ‖orbitSum k f z‖ ≤ 4*C := by
  have h₁ := hz.quarter k
  have h₂ := h₁.quarter k
  have h₃ := h₂.quarter k
  unfold orbitSum
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hf _ hz) (hf _ h₁))) (hf _ h₂))) (hf _ h₃)).trans ?_
  linarith

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

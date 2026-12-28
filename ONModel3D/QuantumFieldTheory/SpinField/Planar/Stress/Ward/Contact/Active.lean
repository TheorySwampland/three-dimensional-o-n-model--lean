module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Leg

/-! Support of a single term of the telescoping center cutoff.
The support and the exterior positions are invariant under the active turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n j : ℕ} {x : Point 2} {u v h : ℝ}
  {i : Fin n} {y : Config 2 n}

def Active (u : ℝ) (x : Point 2) (i : Fin n) (y : Config 2 n) : Prop :=
  (∀ b, u/2 ≤ radius (y b - x)) ∧ radius (y i - x) ≤ 2*u

def Alone (v : ℝ) (x : Point 2) (i : Fin n) (y : Config 2 n) : Prop :=
  ∀ b, b ≠ i → v ≤ radius (y b - x)

def gate (j : ℕ) (x : Point 2) (i : Fin n) (y : Config 2 n) : ℝ :=
  legMask j false i (Fin.cons x y)

theorem gate_eq (j : ℕ) (x : Point 2) (i : Fin n) (y : Config 2 n) :
    gate j x i y = ∏ b, legCut j false i b (x - y b) := by
  simp [gate, legMask]

theorem gate_mem (j : ℕ) (x : Point 2) (i : Fin n) (y : Config 2 n) :
    gate j x i y ∈ Set.Icc (0:ℝ) 1 := by
  rw [gate_eq]
  exact ⟨Finset.prod_nonneg fun _ _ => (legCut_mem_Icc _ _ _ _ _).1,
    Finset.prod_le_one₀ (fun _ _ => (legCut_mem_Icc _ _ _ _ _).1)
      (fun _ _ => (legCut_mem_Icc _ _ _ _ _).2)⟩

theorem active_of_gate (hg : gate j x i y ≠ 0) : Active (shellSize j) x i y := by
  rw [gate_eq] at hg
  have he (b : Fin n) : legCut j false i b (x - y b) ≠ 0 :=
    fun h => hg (Finset.prod_eq_zero (Finset.mem_univ b) h)
  constructor
  · intro b
    have hu := (legCut_far (he b)).le
    rw [shellSize_succ, ← Geometry.radius_neg (x - y b), neg_sub] at hu
    exact hu
  rw [← Geometry.radius_neg, neg_sub]
  exact (legCut_near (he i)).le

theorem radius_move (x : Point 2) (k : Fin 3) (i b : Fin n) (y : Config 2 n) :
    radius (move x k i y b - x) = radius (y b - x) := by
  rw [move_apply]
  split
  · rw [around_apply, add_sub_cancel_right, quarter_radius]
  rfl

theorem gate_move (j : ℕ) (x : Point 2) (k : Fin 3) (i : Fin n) (y : Config 2 n) :
    gate j x i (move x k i y) = gate j x i y := by
  rw [gate_eq, gate_eq]
  refine Finset.prod_congr rfl fun b _ => ?_
  have he : radius (x - move x k i y b) = radius (x - y b) := by
    rw [← Geometry.radius_neg, neg_sub, radius_move, ← Geometry.radius_neg, neg_sub]
  simp only [legCut, stagedCut, shellCut, innerCut, radialCut, he]

theorem Active.move (ha : Active u x i y) (k : Fin 3) : Active u x i (Contact.move x k i y) := by
  simpa only [Active, radius_move] using ha

theorem Alone.move (ha : Alone v x i y) (k : Fin 3) : Alone v x i (Contact.move x k i y) := by
  simpa only [Alone, radius_move] using ha

theorem Active.shell (ha : Active u x i y) (hu : 0 < u) :
    Shell ((4*u)⁻¹ • (y i - x)) := by
  have hp : 0 < 4*u := by positivity
  unfold Shell
  rw [Geometry.radius_smul (inv_nonneg.mpr hp.le), inv_mul_eq_div]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [ha.1 i]), (div_le_iff₀ hp).mpr (by linarith [ha.2])⟩

def Clear (x : Point 2) (k : Fin 3) (i : Fin n) (y : Config 2 n) : Prop :=
  let e := move x k i
  Function.Injective y ∧ Function.Injective (e y) ∧
    Function.Injective (e (e y)) ∧ Function.Injective (e (e (e y)))

theorem move_tail (x : Point 2) (k : Fin 3) (i : Fin (n+1)) (y : Config 2 (n+1)) :
    move x k i y ∘ i.succAbove = y ∘ i.succAbove := by
  funext b
  simp [move_apply, Fin.succAbove_ne]

theorem move_mark {i : Fin n} {y : Config 2 n} {ρ : ℝ} (he : y i = ρ • z + x) (k : Fin 3) :
    move x k i y i = ρ • quarter k z + x := by
  rw [move_apply, ite_eq_left rfl, he, around_scaled]

theorem moved_marked (hc : G.IsConformal (fun _ => Δ))
    {i : Fin (n+1)} {y : Config 2 (n+1)} {ρ : ℝ} {k : Fin 3}
    (hy : Clear x k i y) (hh : 0 < h) (hh' : h < u/2) (ha : Active u x i y)
    (l : Fin (n+1) → Fin 2) (A : Tensor) (he : y i = ρ • z + x) :
    movedSum x k i (splitStress G Δ B h A x (.inl ∘ l)) y =
      orbitSum k (marked G Δ B h ρ A x (l i) (l ∘ i.succAbove) (y ∘ i.succAbove)) z := by
  have h₁ := ha.move k
  have h₂ := h₁.move k
  have h₃ := h₂.move k
  have p₁ := move_mark he k
  have p₂ := move_mark p₁ k
  have p₃ := move_mark p₂ k
  unfold movedSum orbitSum
  dsimp only
  rw [split_marked hc hy.1 hh (fun b => hh'.trans_le (ha.1 b)) l A i he,
    split_marked hc hy.2.1 hh (fun b => hh'.trans_le (h₁.1 b)) l A i p₁,
    split_marked hc hy.2.2.1 hh (fun b => hh'.trans_le (h₂.1 b)) l A i p₂,
    split_marked hc hy.2.2.2 hh (fun b => hh'.trans_le (h₃.1 b)) l A i p₃]
  simp only [move_tail]

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

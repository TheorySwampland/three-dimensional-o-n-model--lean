module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A coordinate plane uses quadratically many cells in an enclosing cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

open Angle
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {m r d J L : ℕ} {A : Finset Site}

private def layer (d m : ℕ) (p : Fin 3 × ℤ) : Finset Site :=
  Fintype.piFinset fun i =>
    if i = p.1 then {p.2 / (m + 1 : ℕ)} else Finset.Icc (-(d : ℤ)) d

private theorem layer_card (d m : ℕ) (p : Fin 3 × ℤ) :
    (layer d m p).card = (2 * d + 1) ^ 2 := by
  have h : (Finset.Icc (-(d : ℤ)) d).card = 2 * d + 1 := by rw [Int.card_Icc]; omega
  rw [layer, Fintype.card_piFinset, Fin.prod_univ_three]
  obtain ⟨i, z⟩ := p
  fin_cases i <;> simp [h, sq]

private theorem layer_count (h : Flat J A) (ha : A ⊆ box (d * (m + 1))) :
    Fintype.card ↥(A.image (Patch.index 0 m)) ≤ J * (2 * d + 1) ^ 2 := by
  obtain ⟨P, hp, hu⟩ := h
  have hsub : A.image (Patch.index 0 m) ⊆ P.biUnion (layer d m) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨p, hp, he⟩ := hu x hx
    have hb := Patch.index_mem (c := 0) (d := d) (r := m) (x := x) (by simpa using ha hx)
    refine Finset.mem_biUnion.mpr ⟨p, hp, Fintype.mem_piFinset.mpr fun j => ?_⟩
    by_cases hj : j = p.1
    · simp [hj, Patch.index, he]
    · rw [ite_eq_right hj]
      exact Fintype.mem_piFinset.mp hb j
  rw [Fintype.card_coe]
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  simp only [layer_card, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hp

private theorem size (hm : 1 ≤ m) (hr : m ≤ r) (L : ℕ) :
    ∃ d : ℕ, L * r ≤ d * (m + 1) ∧
      (2 * (d : ℝ) + 1) ≤ (2 * L + 3 : ℝ) * (r / (m : ℝ)) := by
  let d := L * r / m + 1
  have hm' : (0 : ℝ) < m := by positivity
  have h₁ := Nat.mod_lt (L * r) (show 0 < m from hm)
  have h₂ := Nat.mod_add_div (L * r) m
  have h₃ := Nat.div_mul_le_self (L * r) m
  refine ⟨d, ?_, ?_⟩
  · rw [Nat.mul_add]
    unfold d
    rw [Nat.add_mul, Nat.mul_comm (_ / m) m]
    omega
  · rw [← mul_div_assoc, le_div_iff₀ hm']
    have hd : (2 * d + 1) * m ≤ (2 * L + 3) * r := by
      unfold d
      nlinarith only [h₃, hr]
    exact_mod_cast hd

/-- A linear angular cost for each patch adds to a bound proportional
to the area measured on the separation scale. -/
theorem uniform_flat (ht : Current.BoundedTwist) (L J : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ m r : ℕ, 1 ≤ m → m ≤ r → ∀ (A B : Finset Site),
      A ⊆ box (L * r) → Flat J A →
      (∀ x ∈ A, ∀ y ∈ B, (m : ℝ) ≤ ‖x - y‖) →
      ∀ Ω, UniformCross Ω A B (M * ((r : ℝ) / m) ^ 2) := by
  obtain ⟨C,hC,h⟩ := uniform_separated ht 1 zero_le_one
  refine ⟨((J : ℝ) + 1) * (2 * L + 3 : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro m r hm hr A B ha hf hs Ω
  obtain ⟨d,hd,hsize⟩ := size hm hr L
  have hk := layer_count hf (ha.trans (box_le_box hd))
  have hb (i : ↥(A.image (Patch.index 0 m))) :
      UniformCross Ω B (Patch.piece A 0 m i) C := by
    obtain ⟨y, _, hy⟩ := Patch.center i
    refine uniformCross_swap (h m (by positivity) y _ B ?_ ?_ Ω)
    · intro x hx
      rw [one_mul]
      exact Critical.mem_box_norm.mp (hy x hx)
    · exact fun x hx => hs x (Patch.subset i hx)
  have hu := uniformCross_swap (uniformCross_cover _ Patch.subset (Patch.cover 0 m) hb)
  intro t ht'
  refine (hu t ht').trans ?_
  have hh : (Fintype.card ↥(A.image (Patch.index 0 m)) : ℝ) ≤
      (J : ℝ) * (2 * d + 1 : ℝ) ^ 2 := by exact_mod_cast hk
  calc
    _ ≤ ((J : ℝ) + 1) * ((2 * L + 3 : ℝ) * (r / (m : ℝ))) ^ 2 * C := by
      refine mul_le_mul_of_nonneg_right (hh.trans ?_) hC.le
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end

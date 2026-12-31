module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Inverse
public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Definition
import Mathlib.Tactic

/-! A real linear test as a finite sum of complex Fourier components.
The label for the spatial constant is counted once. Every nonconstant
real pair is split into two conjugate contributions of equal size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}

def coordinate (a : Pair N) (i : Fin N) : ℂ :=
  a.1 i + a.2 i * Complex.I

def multiplier (A : ℝ) (k : Label) :=
  Real.sqrt 2 / Real.sqrt (A / (2 * Shape.omega k.val)) / 2

def symbol (m A : ℝ) (r M : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) (j : ℤ) : ℂ :=
  match v with
  | none => ((c.1 i / m : ℝ) : ℂ) * (Sum.phase r M j - 1)
  | some (k,_) => multiplier A k.val *
      (coordinate (c.2 k).1 i + Sum.phase r M j * coordinate (c.2 k).2 i)

def orient (v : Slot S) (z : ℂ) : ℂ := if forward v then conj z else z

def term (m A : ℝ) (r : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) (j : ℤ)
    (σ : Box L M → Spin N) : ℂ :=
  orient v (symbol m A r M c i v j * level (spatial v) i j σ)

def packet (m A : ℝ) (r : ℕ) (c : Full N S) (B : Finset ℤ)
    (σ : Box L M → Spin N) : ℂ :=
  ∑ i, ∑ v : Slot S, ∑ j ∈ B, term m A r c i v j σ

def Symmetric (B : Finset ℤ) : Prop := ∀ j ∈ B, -j ∈ B

theorem enlarge (B : Finset ℤ) : ∃ D, B ⊆ D ∧ Symmetric D := by
  refine ⟨B ∪ B.image (-·),Finset.subset_union_left,fun j hj => ?_⟩
  rcases Finset.mem_union.mp hj with h|h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
  rw [neg_neg]
  exact Finset.mem_union_left _ hl

theorem level_neg (i : Fin N) (j : ℤ) (σ : Box L M → Spin N) :
    level 0 i (-j) σ = conj (level 0 i j σ) := by
  rw [level,level,show (-j, (0:Momentum)) = -(j,(0:Momentum)) by simp,
    Shape.reading_neg,map_div₀,Complex.conj_ofReal]

theorem phase_neg (r M : ℕ) (j : ℤ) : Sum.phase r M (-j) = conj (Sum.phase r M j) := by
  rw [Sum.phase,Sum.phase,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem packet_real (m A : ℝ) (r : ℕ) (c : Full N S) {B : Finset ℤ} (hB : Symmetric B)
    (σ : Box L M → Spin N) :
    conj (packet m A r c B σ) = packet m A r c B σ := by
  rw [packet,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option,Fintype.sum_prod_type,map_add]
  congr 1
  · rw [map_sum]
    refine Finset.sum_bij (fun j _ => -j) hB (fun _ _ _ _ h => neg_injective h)
      (fun j hj => ⟨-j,hB j hj,neg_neg j⟩) (fun j _ => ?_)
    simp only [term,orient,forward,Bool.false_eq_true,ite_false,symbol,spatial,
      map_mul,map_sub,map_one,Complex.conj_ofReal,level_neg,phase_neg]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_bool,term,orient,forward,Bool.false_eq_true,ite_false,ite_true,
    symbol,spatial,map_add,map_sum,starRingEnd_self_apply,add_comm]

theorem symbol_zero (m A : ℝ) (r M : ℕ) (c : Full N S) (i : Fin N) {v : Slot S} {j : ℤ}
    (hz : (j,spatial v) = (0 : Frequency)) : symbol m A r M c i v j = 0 := by
  obtain ⟨rfl,hk⟩ := Prod.mk.inj hz
  rcases v with _|⟨k,b⟩
  · simp [symbol,Sum.phase_zero]
  exact (k.val.val.property hk).elim

theorem symbol_bound (m A : ℝ) (r M : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) :
    ∃ C : ℝ, ∀ j, ‖symbol m A r M c i v j‖ ≤ C := by
  rcases v with _|⟨k,b⟩
  · refine ⟨|c.1 i / m| * (1+1),fun j => ?_⟩
    rw [symbol,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [Sum.phase_norm,norm_one] using norm_sub_le (Sum.phase r M j) 1
  refine ⟨|multiplier A k.val| *
    (‖coordinate (c.2 k).1 i‖ + ‖coordinate (c.2 k).2 i‖), fun j => ?_⟩
  rw [symbol,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans ?_) (abs_nonneg _)
  rw [norm_mul,Sum.phase_norm,one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end

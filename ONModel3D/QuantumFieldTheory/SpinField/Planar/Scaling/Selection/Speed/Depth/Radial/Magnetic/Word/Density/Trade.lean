module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Result

/-! A first moment estimate with a polynomial loss and an arbitrarily
small remainder in a stronger spatial norm. The exponent of the first
loss stays fixed as the order of the remainder grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Reference Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg moment_zero moment_add moment_product moment_step)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

theorem weight_mul (i j n : ℕ) : stageWeight (i+j) n = stageWeight i n * stageWeight j n := pow_add _ _ _

theorem weight_nonneg (k n : ℕ) : 0 ≤ stageWeight k n := zero_le_one.trans (weight_one ..)

theorem weight_le {i j : ℕ} (h : i ≤ j) (n : ℕ) : stageWeight i n ≤ stageWeight j n :=
  pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) h

def Trade (f : ℕ → regular hk → ℝ) : Prop :=
  ∃ d : ℕ, ∀ k : ℕ, ∃ C ≥ (0:ℝ), ∃ g : regular hk → ℝ, RegularBound g ∧
    ∀ n x, stageWeight k n * f n x ≤ C * (stageWeight (k+d) n * moment 1 x) + g x

theorem bound_zero : RegularBound (fun _ : regular hk => (0:ℝ)) :=
  ⟨0,2,le_rfl,0,le_rfl,fun _ => by rw [zero_mul]⟩

namespace Trade
variable {f g : ℕ → regular hk → ℝ}

theorem initial : Trade (fun _ x => moment (hk := hk) 1 x) :=
  ⟨0,fun _ => ⟨1,zero_le_one,_,bound_zero,fun n x => by rw [add_zero,one_mul,add_zero]⟩⟩

theorem zero : Trade (fun _ (_ : regular hk) => 0) :=
  ⟨0,fun _ => ⟨0,le_rfl,_,bound_zero,fun n x => by rw [zero_mul,mul_zero,add_zero]⟩⟩

theorem mono (h : Trade f) (he : ∀ n x, g n x ≤ f n x) : Trade g := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,fun k => ?_⟩
  obtain ⟨C,hC,u,hu,h⟩ := hd k
  exact ⟨C,hC,u,hu,fun n x => (mul_le_mul_of_nonneg_left (he n x) (weight_nonneg k n)).trans (h n x)⟩

theorem add (h : Trade f) (h' : Trade g) : Trade (fun n x => f n x + g n x) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := h'
  refine ⟨max d e,fun k => ?_⟩
  obtain ⟨C,hC,u,hu,h⟩ := hd k
  obtain ⟨D,hD,v,hv,h'⟩ := he k
  refine ⟨C+D,add_nonneg hC hD,_,hu.add hv,fun n x => ?_⟩
  rw [mul_add,add_mul,add_add_add_comm (C*_)]
  refine (add_le_add (h n x) (h' n x)).trans (add_le_add (add_le_add_left ?_ _) (add_le_add_left ?_ _))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (weight_le (Nat.add_le_add_left (le_max_left ..) k) n) (moment_nonneg ..)) hC
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (weight_le (Nat.add_le_add_left (le_max_right ..) k) n) (moment_nonneg ..)) hD

theorem scale (h : Trade f) {c : ℝ} (hc : 0 ≤ c) : Trade (fun n x => c * f n x) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,fun k => ?_⟩
  obtain ⟨C,hC,u,hu,h⟩ := hd k
  refine ⟨c*C,mul_nonneg hc hC,_,hu.smul hc,fun n x => ?_⟩
  rw [mul_left_comm,mul_assoc c C,← mul_add]
  exact mul_le_mul_of_nonneg_left (h n x) hc

theorem sum {I : Type*} {s : Finset I} {F : I → ℕ → regular hk → ℝ}
    (h : ∀ i ∈ s, Trade (F i)) : Trade (fun n x => ∑ i ∈ s, F i n x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (hk := hk))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
end Trade

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end

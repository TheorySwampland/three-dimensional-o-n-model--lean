module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Finite

/-! Control each coefficient of the actual finite conditional using
its normalized triangular recursion. The input may vary with the
observation radius. -/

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

namespace Tested

variable {f g h : ℕ → regular hk → regular hk}

theorem zero : Tested (fun _ (_ : regular hk) => 0) := by
  refine ⟨fun _ _ => ⟨0,_,bound_zero,fun n x => ?_⟩,Trade.zero.mono fun _ _ => ?_⟩
  · rw [moment_zero,mul_zero]
  exact (moment_zero _ _).le

theorem combine (hf : Tested f) (hg : Tested g)
    (hh : ∀ p : ℕ, 1 ≤ p → ∀ n x, moment p (h n x) ≤ moment p (f n x) + moment p (g n x)) :
    Tested h := by
  refine ⟨fun p hp => ?_,(hf.first.add hg.first).mono (hh 1 le_rfl)⟩
  obtain ⟨d,a,ha,h₁⟩ := hf.high p hp
  obtain ⟨e,b,hb,h₂⟩ := hg.high p hp
  refine ⟨max d e,_,ha.add hb,fun n x => ?_⟩
  have hx : 0 ≤ a x := nonneg_of_mul_nonneg_right ((moment_nonneg ..).trans (h₁ n x))
    (zero_lt_one.trans_le (weight_one ..))
  have hy : 0 ≤ b x := nonneg_of_mul_nonneg_right ((moment_nonneg ..).trans (h₂ n x))
    (zero_lt_one.trans_le (weight_one ..))
  rw [mul_add]
  exact (hh p (by omega) n x).trans (add_le_add
    ((h₁ n x).trans (mul_le_mul_of_nonneg_right (weight_le (le_max_left ..) _) hx))
    ((h₂ n x).trans (mul_le_mul_of_nonneg_right (weight_le (le_max_right ..) _) hy)))

theorem sub (hf : Tested f) (hg : Tested g) : Tested (fun n x => f n x - g n x) :=
  hf.combine hg fun _ hp _ _ => Letter.Period.Local.Control.moment_sub hp _ _

theorem sum {I : Type*} {s : Finset I} {F : I → ℕ → regular hk → regular hk}
    (hf : ∀ i ∈ s, Tested (F i)) : Tested (fun n x => ∑ i ∈ s, F i n x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self ..)).combine
      (ih fun j hj => hf j (mem_insert_of_mem hj)) fun _ hp _ _ => moment_add hp _ _

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hk}
    {W : ℕ → LocalTest.Density ι e}

theorem posterior (S : ℕ → Finset Site) (h : ∀ d, Growth (fun n => (W n).entry d))
    (d : ι →₀ ℕ) : Tested (fun n x => Insertion.read (W n) (S n) x d) := by
  let : WellFoundedLT (ι →₀ ℕ) := Finsupp.wellFoundedLT_of_finite
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    simp_rw [Insertion.recursion _ _ _ d]
    exact ((mul (h d) id).step e S).sub
      (sum fun r hr => mul ((h r.1).step e S) (ih r.2 (Insertion.earlier_mem hr).2))

end Tested

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end

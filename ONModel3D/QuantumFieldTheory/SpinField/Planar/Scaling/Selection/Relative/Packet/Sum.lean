module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Summation

/-! Read the regular sum through a map controlled by any one layer
seminorm. This applies to the low energy readings even when they
are unbounded on the whole observation Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open Filter Finset
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℕ → regular hk} {J : regular hk →ₗ[ℝ] V}

def Absolute (f : ℕ → regular hk) : Prop :=
  ∀ k p : ℕ, 2 ≤ p → Summable fun n => size hk k p (f n).val

def Controlled (J : regular hk →ₗ[ℝ] V) : Prop :=
  ∃ k p : ℕ, 2 ≤ p ∧ ∃ C ≥ (0:ℝ), ∀ x, ‖J x‖ ≤ C * size hk k p x.val

theorem Absolute.summable (h : Absolute f) : Summable fun n => (f n).val :=
  (Center.Test.summable_norm (h 0 2 le_rfl)).of_norm

def Absolute.total (h : Absolute f) : regular hk :=
  ⟨∑' n, (f n).val,Center.Test.regular_sum h⟩

theorem Absolute.sum (h : Absolute f) : HasSum (fun n => (f n).val) h.total.val :=
  h.summable.hasSum

theorem Absolute.size_le (h : Absolute f) (k p : ℕ) (hp : 2 ≤ p) :
    size hk k p h.total.val ≤ ∑' n, size hk k p (f n).val :=
  Center.Test.sum_le hp h.summable (h k p hp)

theorem Absolute.tail (h : Absolute f) (k p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    size hk k p (h.total - ∑ j ∈ range n, f j).val ≤
      ∑' j, size hk k p (f (j+n)).val := by
  rw [Submodule.coe_sub,Submodule.coe_sum,← h.sum.tsum_eq,← h.summable.sum_add_tsum_nat_add n,
    add_sub_cancel_left]
  exact Center.Test.sum_le (f := fun j => f (j+n)) hp
    ((summable_nat_add_iff n).mpr h.summable)
    ((summable_nat_add_iff n).mpr (h k p hp))

theorem Absolute.read (h : Absolute f) (hJ : Controlled J) :
    Tendsto (fun n => ∑ j ∈ range n, J (f j)) atTop (𝓝 (J h.total)) := by
  obtain ⟨k,p,hp,C,hC,hb⟩ := hJ
  have ht := (tendsto_sum_nat_add fun n => size hk k p (f n).val).const_mul C
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [norm_sub_rev,← map_sum,← map_sub]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (h.tail k p hp n) hC)

theorem Absolute.killed (h : Absolute f) (hJ : Controlled J) (hz : ∀ n, J (f n) = 0) :
    J h.total = 0 := by
  apply tendsto_nhds_unique (h.read hJ)
  simp only [hz,sum_const_zero]
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end

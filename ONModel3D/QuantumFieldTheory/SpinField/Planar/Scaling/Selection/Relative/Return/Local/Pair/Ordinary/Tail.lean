module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Ordinary.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut.Definition

/-! Polynomially weighted spatial layers control the error of cutting a
regular test to an actual finite letter table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Meet.Reading Meet.Reading.Orbit Finset
open Meet.Reading.Orbit.Insertion (crop)
open Letter.Packet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : regular hk →ₗ[ℝ] V}

theorem crop_approximation (hJ : Controlled J) (x : regular hk) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ n : ℕ, ‖J x - J (crop hk n x)‖ ≤ C / ((n:ℝ)+1)^k := by
  let f := fun j => J (piece x j)
  let a := fun j => Orbit.weight k j * ‖f j‖
  have ha : Summable a := hJ.piece x k
  have hnon (j : ℕ) : 0 ≤ a j :=
    mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (norm_nonneg _)
  have hf : HasSum f (J x) := hJ.read_sum x
  refine ⟨∑' j, a j,tsum_nonneg hnon,fun n => ?_⟩
  have hc : crop hk n x = ∑ j ∈ range (n+2), piece x j := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact ((source hk).sum_slice cubes (n+1) x.val).symm
  have he : J x - J (crop hk n x) = ∑' j : ℕ, f (j+(n+2)) := by
    rw [hc,map_sum,← hf.tsum_eq,← hf.summable.sum_add_tsum_nat_add (n+2),add_sub_cancel_left]
  let S := (n:ℝ)+1
  have hp : 0 < S := by positivity
  have hb (j : ℕ) : ‖f (j+(n+2))‖ ≤ a (j+(n+2)) / S^k := by
    apply (le_div_iff₀ (pow_pos hp _)).mpr
    rw [mul_comm ‖f (j+(n+2))‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    apply pow_le_pow_left₀ hp.le
    change (n:ℝ)+1 ≤ ((j+(n+2):ℕ):ℝ)+1
    exact add_le_add (Nat.cast_le.mpr (by omega)) le_rfl
  have ha' := ((summable_nat_add_iff (n+2)).mpr ha).div_const (S^k)
  have hsum : Summable (fun j : ℕ => ‖f (j+(n+2))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb ha'
  rw [he]
  calc
    _ ≤ ∑' j : ℕ, ‖f (j+(n+2))‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' j : ℕ, a (j+(n+2))/S^k := hsum.tsum_le_tsum hb ha'
    _ = (∑' j : ℕ, a (j+(n+2)))/S^k := tsum_div_const
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hp.le _)
      rw [← ha.sum_add_tsum_nat_add (n+2)]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => hnon j)

theorem crop_norm (x : regular hk) (n : ℕ) : ‖(crop hk n x).val‖ ≤ ‖x.val‖ := by
  change ‖(source hk).localize (box n) x.val‖ ≤ ‖x.val‖
  exact (source hk).localize_norm (box n) x.val

theorem crop_hilbert_approximation (x : regular hk) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ n : ℕ, ‖x.val - (crop hk n x).val‖ ≤ C / ((n:ℝ)+1)^k := by
  have hJ : Controlled (regular hk).subtype :=
    ⟨0,2,le_rfl,1,zero_le_one,fun f => by
      rw [one_mul]
      exact Letter.Center.Test.norm_le f⟩
  exact crop_approximation hJ x k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end

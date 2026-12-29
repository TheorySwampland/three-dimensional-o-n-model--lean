module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Piece

/-! Costs of the finite-dimensional correction. Each fixed moment
is a genuine norm after taking the usual Lp representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference MeasureTheory
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open Meet.Reading.Orbit renaming weight → layerWeight
open LocalTest (regular regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : regular hk →ₗ[ℝ] V}

def testLp (hk : K.push q = q) (p : ℕ) : regular hk →ₗ[ℝ] Lp ℝ p q.toMeasure where
  toFun x := (regular_moment x p).toLp _
  map_add' x y :=
    ((regular_moment (x+y) p).toLp_congr ((regular_moment x p).add (regular_moment y p))
      (Lp.coeFn_add x.val y.val)).trans (MemLp.toLp_add _ _)
  map_smul' c x :=
    ((regular_moment (c • x) p).toLp_congr ((regular_moment x p).const_smul c)
      (Lp.coeFn_smul c x.val)).trans (MemLp.toLp_const_smul _ _)

theorem testLp_norm (x : regular hk) (p : ℕ) :
    ‖testLp hk p x‖ = lpNorm x.val p q.toMeasure := by
  change ‖(regular_moment x p).toLp _‖ = _
  rw [Lp.norm_toLp,toReal_eLpNorm]

theorem testLp_bound [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] regular hk)
    (p : ℕ) (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ y, lpNorm (B y).val p q.toMeasure ≤ C * ‖y‖ := by
  have : Fact (1 ≤ (p:ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ p)⟩
  let L := ((testLp hk p).comp B).toContinuousLinearMap
  exact ⟨‖L‖,norm_nonneg _,fun y => (testLp_norm (B y) p).symm.le.trans (L.le_opNorm y)⟩

theorem Controlled.piece (h : Controlled J) (x : regular hk) (a : ℕ) :
    Summable (fun n => layerWeight a n * ‖J (piece x n)‖) := by
  obtain ⟨k,p,hp,C,hC,hb⟩ := h
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (zero_le_one.trans (weight_one ..)) (norm_nonneg _)) ?_
    ((weighted_piece x a k p hp).mul_left C)
  intro n
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb _) (zero_le_one.trans (weight_one ..))

theorem corrected_sum [FiniteDimensional ℝ V] (h : Controlled J)
    (B : V →ₗ[ℝ] regular hk) (x : regular hk) (a p : ℕ) (hp : 2 ≤ p) :
    Summable fun n => layerWeight a n *
      lpNorm ((piece x n) - B (J (piece x n))).val p q.toMeasure := by
  have : Fact (1 ≤ (p:ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ p)⟩
  obtain ⟨C,_,hb⟩ := testLp_bound B p hp
  have hs := (series hk x a p hp).add ((h.piece x a).mul_left C)
  refine Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg) ?_ hs
  intro n
  change _ ≤ layerWeight a n * lpNorm (piece x n).val p q.toMeasure +
    C * (layerWeight a n * ‖J (piece x n)‖)
  rw [mul_left_comm C,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (weight_one ..))
  rw [← testLp_norm,map_sub]
  apply (norm_sub_le ..).trans
  rw [testLp_norm,testLp_norm]
  exact add_le_add le_rfl (hb _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Stable

/-! Decompose a symmetric regular test with vanishing low readings
into genuine local tests with the same constraints. The correction
is chosen once on a fixed box and summed before iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference MeasureTheory Filter Finset
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → layerWeight
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : regular hk →ₗ[ℝ] V} {π : Module.End ℝ (regular hk)} {x : regular hk}

structure Retraction (π : Module.End ℝ (regular hk)) : Prop where
  square : ∀ x, π (π x) = π x
  extends_L2 : Extends π
  localize : ∀ n x, Localized n x → Localized n (π x)
  bounded : ∀ p : ℕ, 2 ≤ p → ∃ D ≥ (0:ℝ), ∀ x, lpNorm (π x).val p q.toMeasure ≤
    D * lpNorm x.val p q.toMeasure

def invisible (π : Module.End ℝ (regular hk)) (J : regular hk →ₗ[ℝ] V) :
    Set (regular hk) := {x | π x = x ∧ J x = 0}

omit [FiniteDimensional ℝ V] in
theorem Controlled.read_sum (h : Controlled J) (x : regular hk) :
    HasSum (fun n => J (Packet.piece x n)) (J x) := by
  have hs : Summable (fun n => ‖J (Packet.piece x n)‖) := by
    simpa only [layerWeight,pow_zero,one_mul] using h.piece x 0
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  simpa only [piece_sum] using (piece_absolute x).read h

theorem Retraction.decompose (h : Retraction π) (hj : Controlled J)
    (he : ∀ y, J (π y) = J y) (hx : x ∈ invisible π J) :
    ∃ (R : ℕ) (f : ℕ → regular hk),
      (∀ n, f n ∈ invisible π J ∧ Localized (R+n) (f n)) ∧
      HasSum (fun n => (f n).val) x.val ∧
      ∀ a p : ℕ, 2 ≤ p → Summable fun n => layerWeight a n * lpNorm (f n).val p q.toMeasure := by
  obtain ⟨R,B,hR,hB⟩ := frame J
  let f (n) := π (piece x n - B (J (piece x n)))
  refine ⟨R,f,fun n => ⟨⟨h.square _,?_⟩,?_⟩,?_,fun a p hp => ?_⟩
  · unfold f
    rw [he,map_sub,hB n _ (piece_local x n),sub_self]
  · exact h.localize _ _ (((piece_local x n).mono (Nat.le_add_left n R)).sub
      ((hR _).mono (Nat.le_add_right R n)))
  · let L := ((regular hk).subtype.comp B).toContinuousLinearMap
    have hu := L.hasSum (hj.read_sum x)
    rw [hx.2,map_zero] at hu
    have hv := (piece_absolute x).sum
    rw [piece_sum] at hv
    obtain ⟨T,hT⟩ := h.extends_L2
    have hw := T.hasSum (hv.sub hu)
    rw [sub_zero,hT,hx.1] at hw
    refine hw.congr_fun fun n => ?_
    exact (hT (piece x n - B (J (piece x n)))).symm
  obtain ⟨D,hD,hb⟩ := h.bounded p hp
  refine Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg) ?_
    ((corrected_sum hj B x a p hp).mul_left D)
  intro n
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hb _) (zero_le_one.trans (weight_one ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end

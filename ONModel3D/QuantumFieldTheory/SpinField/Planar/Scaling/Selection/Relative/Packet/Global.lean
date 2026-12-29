module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Block

/-! On the common kernel the local moment estimate is sufficient.
Sum over the corrected spatial pieces at each time, and then over
time. No operator-norm convergence of the posterior is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference MeasureTheory
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open Meet.Reading.Orbit renaming weight → layerWeight
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : regular hk →ₗ[ℝ] V} {π P : Module.End ℝ (regular hk)} {x : regular hk}

theorem Extends.power_sum (h : Extends P) {f : ℕ → regular hk}
    (hf : HasSum (fun n => (f n).val) x.val) (t : ℕ) :
    HasSum (fun n => ((P^t) (f n)).val) ((P^t) x).val := by
  obtain ⟨T,hT⟩ := h
  induction t with
  | zero => exact hf
  | succ t ih =>
    simp_rw [pow_succ',mul_apply_eq_comp,← hT]
    exact T.hasSum ih

theorem Costs.absolute (h : Costs P (invisible π J)) (hP : Extends P) (hπ : Retraction π)
    (hj : Controlled J) (he : ∀ y, J (π y) = J y) (hx : x ∈ invisible π J) :
    Absolute fun n : ℕ => (P^n) x := by
  obtain ⟨R,f,hf,hs,hw⟩ := hπ.decompose hj he hx
  intro k p hp
  obtain ⟨a,c,hc,h₀,hb⟩ := h k p hp
  let u n := layerWeight a (R+n) * lpNorm (f n).val (↑(2*p : ℕ)) q.toMeasure
  have hu : Summable u := by
    refine Summable.of_nonneg_of_le (fun n =>
      mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg) ?_
      ((hw a (2*p) (by omega)).mul_left (layerWeight a R))
    intro n
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_add a R n) lpNorm_nonneg
  refine Summable.of_nonneg_of_le (fun t => size_nonneg ..) ?_ (hc.mul_right (∑' n, u n))
  intro t
  have hv (n) : size hk k p ((P^t) (f n)).val ≤ c t * u n :=
    hb t (R+n) (f n) (hf n).1 (hf n).2
  have hg := Summable.of_nonneg_of_le (fun n => size_nonneg ..) hv (hu.mul_left (c t))
  rw [← (hP.power_sum hs t).tsum_eq,← hu.tsum_mul_left]
  exact (Center.Test.sum_le (f := fun n => (P^t) (f n)) hp (hP.power_sum hs t).summable hg).trans
    (hg.tsum_le_tsum hv (hu.mul_left (c t)))

theorem Decays.absolute (h : Decays P (invisible π J)) (hs : SpatialTail P)
    (hP : Extends P) (hπ : Retraction π) (hj : Controlled J)
    (he : ∀ y, J (π y) = J y) (hx : x ∈ invisible π J) :
    Absolute fun n : ℕ => (P^n) x :=
  (h.costs hs).absolute hP hπ hj he hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end

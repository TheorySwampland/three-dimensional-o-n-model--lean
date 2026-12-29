module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Decay.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Track
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local higher-energy prediction estimates and the reverse spatial
tail give time summability in every polynomially weighted moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Meet Meet.Reading Meet.Reading.Orbit
open Letter.Packet
open Letter.Packet.Field.Annulus (fraction)
open LocalTest (regular reverse)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Estimates hk) (J : regular hk →ₗ[ℝ] V)

private theorem id_retraction : Retraction (LinearMap.id : Module.End ℝ (regular hk)) :=
  ⟨fun _ => rfl,⟨ContinuousLinearMap.id ℝ (Hilbert q),fun _ => rfl⟩,
    fun _ _ h => h,fun _ _ => ⟨1,by norm_num,fun x => by rw [one_mul]; rfl⟩⟩

/-- The actual reverse step has an absolutely summable scaled orbit
on the common kernel of the controlled finite-dimensional readings. -/
theorem absolute_reverse [FiniteDimensional ℝ V] (hJ : Controlled J)
    (hd : Decays (scaledReverse e) (LinearMap.ker J)) {x : regular hk} (hx : J x = 0) :
    Absolute (fun t : ℕ => ((scaledReverse e)^t) x) := by
  apply Decays.absolute (π := LinearMap.id) (J := J) _ (scaledReverse_spatialTail e)
    (scaledReverse_extends e) id_retraction hJ (fun _ => rfl) ⟨rfl,hx⟩
  exact fun p hp => by
    obtain ⟨a,C,ρ,hC,hρ,hρ',h⟩ := hd p hp
    exact ⟨a,C,ρ,hC,hρ,hρ',fun t n x hx => h t n x (LinearMap.mem_ker.mpr hx.2)⟩

/-- The exponential rate in the annular estimate can be written in
terms of the physical fraction before rescaling the reverse operator. -/
theorem decays_of_cylinder_moments {α : ℝ} (ha : 3 < α) (hw : 1 < (width m:ℝ))
    (h : ∀ p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ t n : ℕ, ∀ x : regular hk, J x = 0 →
      (∃ f : (↥(box n) → A) → ℝ, x.val = (Hilbert.tests q).expand (box n) f) →
      lpNorm (((reverse e)^t) x).val p q.toMeasure ≤
        C * (((fraction m).val ^ α)^t * (Orbit.weight 4 n * lpNorm x.val p q.toMeasure))) :
    Decays (scaledReverse e) (LinearMap.ker J) := by
  intro p hp
  obtain ⟨C,hC,hb⟩ := h p hp
  let ρ := (width m:ℝ)^(3-α)
  have h₀ : 0 < (width m:ℝ) := zero_lt_one.trans hw
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h₀ _
  have hρ' : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hw (sub_neg.mpr ha)
  have hrate : (width m:ℝ)^3 * (fraction m).val^α = ρ := by
    change (width m:ℝ)^3 * ((width m:ℝ)⁻¹)^α = (width m:ℝ)^(3-α)
    rw [Real.rpow_sub h₀,Real.rpow_ofNat,Real.inv_rpow h₀.le,div_eq_mul_inv]
  refine ⟨4,C,ρ,hC,hρ,hρ',fun t n x hx hlocal => ?_⟩
  have hs : cubes.box n ⊆ box n := cubes.increase (Nat.le_succ n)
  let f := fun y => (source hk).average (cubes.box n) y x.val
  have hf : x.val = (Hilbert.tests q).expand (box n) (f ∘ Reading.project hs) := by
    rw [← (Hilbert.tests q).expand_refine hs]
    exact hlocal.symm.trans ((source hk).localize_apply _ _)
  have huo := hb t n x (LinearMap.mem_ker.mp hx) ⟨_,hf⟩
  have ht : 0 ≤ ((width m:ℝ)^3)^t := by positivity
  rw [scaledReverse_power_val,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul ..),
    toReal_eLpNorm,lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left huo ht).trans_eq ?_
  rw [← hrate,mul_pow]
  ring

theorem absolute_of_cylinder_moments [FiniteDimensional ℝ V] (hJ : Controlled J)
    {α : ℝ} (ha : 3 < α) (hw : 1 < (width m:ℝ))
    (h : ∀ p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ t n : ℕ, ∀ x : regular hk, J x = 0 →
      (∃ f : (↥(box n) → A) → ℝ, x.val = (Hilbert.tests q).expand (box n) f) →
      lpNorm (((reverse e)^t) x).val p q.toMeasure ≤
        C * (((fraction m).val ^ α)^t * (Orbit.weight 4 n * lpNorm x.val p q.toMeasure)))
    {x : regular hk} (hx : J x = 0) :
    Absolute (fun t : ℕ => ((scaledReverse e)^t) x) :=
  absolute_reverse e J hJ (decays_of_cylinder_moments e J ha hw h) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Centre

/-! Translation of the normalized dipole and its uniform bounds at every fixed center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable)
open Detect (Row)
open NonGaussian.Bridge.Arm (readCharge)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {u : ℕ → ℕ} {β : ℕ → ℝ} {l : ℕ → Observable → ℝ}

theorem Regularity.shift (h : Regularity u β l) {z : ℕ → Site} {k : ℕ}
    (hz : ∀ᶠ i in atTop, z i ∈ box (k*u i)) :
    Regularity u β (fun i => shiftedRead (l i) (z i)) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨fun n hn => ?_,C,hC,fun n hn δ hδ => ?_⟩
  · filter_upwards [h.reader (k+n) (by omega),hz] with i hi hz'
    exact translated_reader hi hz' (by rw [add_mul])
  filter_upwards [hb (k+n) (by omega) δ hδ,hz] with i hi hz' y hy s hs hs'
  have hw : z i + y ∈ box ((k+n)*u i) := by
    rw [add_mul]
    exact mem_box_norm.mpr ((norm_add_le _ _).trans
      ((add_le_add (mem_box_norm.mp hz') (mem_box_norm.mp hy)).trans_eq (Nat.cast_add ..).symm))
  have he : shiftedRead (shiftedRead (l i) (z i)) y = shiftedRead (l i) (z i+y) := by
    have ht : moveSpin y ∘ moveSpin (z i) = (moveSpin (z i+y) : SpinConfiguration 2 → _) := by
      funext σ x
      simp only [Function.comp_apply,moveSpin,add_assoc]
    funext X
    simp only [shiftedRead,Function.comp_assoc,ht]
  rw [he]
  exact hi _ hw s hs (hs'.trans (Nat.mul_le_mul_right _ (Nat.le_add_left n k)))

variable {B : ℝ} {ν : Collision.State} (hν : Row B ν) (z : Site)

private theorem dipole_move (a b : Site) :
    (Heat.cosine (dipole (a-z) (b-z)) : Observable) ∘ moveSpin z =
      Heat.cosine (dipole a b) := by
  have h (x : Site) : z + (x-z) = x := by abel
  change (Heat.cosine (dipole (z+(a-z)) (z+(b-z))) : Observable) = _
  rw [h,h]

include hν

private theorem move_integral (X : Observable) :
    (∫ σ, X (moveSpin z σ) ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  let e : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2 :=
    { toFun := moveSpin z
      invFun := moveSpin (-z)
      left_inv := fun σ => by funext y; simp [moveSpin]
      right_inv := fun σ => by funext y; simp [moveSpin]
      measurable_toFun := (continuous_move z).measurable
      measurable_invFun := (continuous_move (-z)).measurable }
  exact (hν.reflected.stationary z).integral_comp e.measurableEmbedding X

theorem read_shift (a b : Site) : readCharge ν (dipole (a-z) (b-z)) = readCharge ν (dipole a b) := by
  rw [read_cosine,read_cosine,← move_integral hν z (Heat.cosine (dipole (a-z) (b-z)))]
  exact integral_congr_ae (.of_forall fun σ => congrFun (dipole_move z a b) σ)

theorem response_shift (a b : Site) (N : ℝ) :
    shiftedRead (response ν a b N) z = response ν (a-z) (b-z) N := by
  funext X
  have hp (σ) : Heat.cosine (dipole (a-z) (b-z)) (moveSpin z σ) = Heat.cosine (dipole a b) σ :=
    congrFun (dipole_move z a b) σ
  have hm := move_integral hν z (fun σ => X σ * Heat.cosine (dipole (a-z) (b-z)) σ)
  simp only [hp] at hm
  rw [shiftedRead,response,response,outer,outer,read_shift hν]
  simp only [Function.comp_apply,hm,move_integral hν z X]

theorem response_recenter (a b x y : Site) (N : ℝ) :
    response ν (a-z) (b-z) N (Heat.cosine (dipole (x-z) (y-z))) =
      response ν a b N (Heat.cosine (dipole x y)) := by
  rw [← response_shift hν,shiftedRead,dipole_move]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Flatten
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Power

/-! Scalar action for separately tested readers. Extend one
integral by zero from its placement cube to the ambient space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Expansion
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}

open Column Finset Metric
open Critical.Interaction (Kernel)

variable {m : ℕ} (t : Column.Kit F u Δ η)
    (d : Fin m → Input Δ) {K : Kernel 2} {f : (Fin m → Mass F u) → ℝ}

theorem separate_smul (hf : Separate f) (a : Fin m → ℝ) (Y : Fin m → Mass F u) :
    f (fun i => a i • Y i) = (∏ i, a i) * f Y := by
  let Z (S : Finset (Fin m)) (i : Fin m) := if i ∈ S then a i • Y i else Y i
  suffices ∀ S : Finset (Fin m), f (Z S) = (∏ i ∈ S, a i) * f Y by
    simpa [Z] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [Z]
  | @insert i S hi ih =>
    have hz : Z (insert i S) = Function.update (Z S) i (a i • Y i) := by
      funext j
      by_cases hj : j = i <;> simp [Z,hj]
    obtain ⟨L,hL⟩ := hf (Z S) i
    dsimp only at hL
    have he := hL (Y i)
    have hw : Function.update (Z S) i (Y i) = Z S := by
      funext j
      by_cases hj : j = i <;> simp [Z,hj,hi]
    rw [hw] at he
    rw [hz,hL,map_smul,_root_.smul_apply,smul_eq_mul,← he,ih,prod_insert hi,mul_assoc]

theorem separate_zero (hf : Separate f) (Y : Fin m → Mass F u) (i : Fin m)
    (hi : Y i = 0) : f Y = 0 := by
  obtain ⟨L,hL⟩ := hf Y i
  dsimp only at hL
  have h := hL (Y i)
  rw [Function.update_eq_self,hi] at h
  simpa using h

theorem entire (i : Fin 2) (k : ℕ) {ℓ : Mass F u → ℝ} (hℓ : Tested ℓ) :
    ℓ (t.power i k) = ∫ x : Points k, ℓ (t.source i x) := by
  let B := Set.univ.pi (fun _ : Fin k => closedBall (0 : Point 2) (1/2))
  have hb : (volume : Measure (Points k)).restrict B = Measure.pi (fun _ => cube) :=
    Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure (Point 2)))
      (fun _ => closedBall 0 (1/2))
  rw [t.integral i k hℓ,← hb]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro x hx
  have h : ¬ Good t.q x := by
    intro hg
    have hq : t.q < 1/2 := (lt_of_le_of_lt
      (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans t.layout.protect)
        t.layout.pos.le)) t.layout.room).trans t.layout.small
    exact hx (fun j _ => mem_closedBall_zero_iff.mpr ((hg j).1.trans hq.le))
  obtain ⟨L,hL⟩ := hℓ
  simp [hL,Column.Kit.source,h]

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end

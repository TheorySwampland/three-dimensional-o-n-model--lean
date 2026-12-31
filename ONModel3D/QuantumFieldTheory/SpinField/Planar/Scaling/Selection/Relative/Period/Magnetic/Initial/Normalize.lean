module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Initial
import Mathlib.Tactic.FinCases

/-! The detector reads the normalized leg with coefficient one.
The reference units cancel before integrating the exterior point.
This fixes the normalization of the scalar trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Critical
open Slot (Mass Local Room readAt point)
open Mark (Space Book inside)
open QFTInfra.Foundation (Point)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (Detector)
open Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u Δ σ : ℝ}
    {Q : FieldLaw 2} {η : Wide} {o : F.Tables} {J : Space ℝ →ₗ[ℝ] ℝ}

theorem center_pair (s : System Q Δ) (ha : Mark.Agrees J (normalizedKernel Q) Δ)
    {y : Point 2} (hy : y ≠ 0) (i j : Fin 2) (t : Spacing) :
    t.val^(-Δ) * J (Mark.word ℝ (join (single i y) (leaf ((0,t),j)))) =
      normalizedKernel Q 2 ![i,j] ![y,0] := by
  let w := join (single i y) (leaf ((0,t),j))
  have hi : Function.Injective (![y,0] : Fin 2 → Point 2) := by
    intro p q hp
    fin_cases p <;> fin_cases q
    · rfl
    · exact absurd hp hy
    · exact absurd hp hy.symm
    · rfl
  have hm : Mark.word ℝ w ∈ inside ℝ := by
    refine Submodule.subset_span ⟨w,⟨?_,?_⟩,rfl⟩
    · change ∀ b : Fin 2, (w.2 b).marks = 0
      intro b
      fin_cases b <;> rfl
    have he : (fun b => (w.2 b).center) = ![y,0] := by
      funext b
      fin_cases b <;> rfl
    rw [he]
    exact hi
  have he : Mark.encode Δ (Mark.word ℝ w) =
      t.val^Δ • Mobius.Table.monic ![i,j] ![y,0] := by
    rw [Mark.encode_word,Mobius.Table.monic]
    change (∏ b : Fin 2, fieldAt Δ (w.2 b).pin) = _
    rw [Fin.prod_univ_two,Fin.prod_univ_two]
    change ((1:ℝ)^Δ • MvPolynomial.X (i,y)) * (t.val^Δ • MvPolynomial.X (j,(0:Point 2))) = _
    rw [Real.one_rpow,one_smul,mul_smul_comm]
    rfl
  rw [ha _ hm,he,map_smul,smul_eq_mul,Mobius.Table.value_monic
    (Mobius.Table.symmetric s.geometry.conformal) _ hi,Real.rpow_neg t.property.le,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos t.property Δ).ne']
  rfl

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {b : Book κ} {D : Module.End ℝ (κ → ℝ)}
    (h : Room F u η (F.ratio.val^(Δ+2*σ))) (p : Slot.Placement F u)
    (v : Slot.SpectralWindow o η Δ (F.ratio.val^(Δ+2*σ))) (k : ℕ)
    (s : System Q Δ) (ha : Mark.Agrees J (normalizedKernel Q) Δ)
    (ht : b.Printed J D F (Network.Flow.value F.cost F.period_pos o η.width))

include ha ht s

theorem point_leg (i j : Fin 2) {y : Point 2} (hy : 1 + F.protect < ‖y‖) :
    N.eval _ ((Report.source h p v k).leg j (F.slice o η.width))
      (readAt h.fit.one h.upper η (single i y) o (F.slice o η.width)) =
        normalizedKernel Q 2 ![i,j] ![y,0] := by
  let w := h.centerLeg p j
  have hO := single_remote F i hy
  have hw := hO.join h.fit h.upper w.property
  have hp : Plain (join (single i y) w.val) :=
    Plain.join (fun _ => rfl) (fun _ => rfl)
  have hx : y ≠ 0 := norm_pos_iff.mp ((add_pos one_pos h.fit.pos).trans hy)
  change N.eval _ (h.phi p o j (F.slice o η.width)) (readAt h.fit.one h.upper η (single i y) o (F.slice o η.width)) = _
  rw [Slot.Room.phi,v.gauge.height,map_smul,_root_.smul_apply,smul_eq_mul]
  change _ * Slot.pairing h.fit.one h.upper η (single i y) o (F.slice o η.width) (point η w) = _
  rw [Slot.pairing_point,F.put_slice,b.state_eq J D ht hw
    (Slot.tuned_join F hO.tuned w.property.2.1),b.plain J D h.fit hw hp]
  exact center_pair s ha hx i j _

theorem normalized (a : Detector (1+F.protect)) (i : Fin 2)
    {L : Table.Map (Local F u)}
    (hl : Probe h.fit.one h.upper η i o (F.slice o η.width) (a.probe Δ) L) :
    N.eval _ ((Report.source h p v k).leg i (Report.source h p v k).base) L = 1 := by
  rw [hl]
  refine Eq.trans ?_ ((a.normalized_pair s i i).trans (ite_eq_left rfl))
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport ⇑(a.probe Δ)
  · exact congrArg ((a.probe Δ) y * ·) (point_leg h p v k s ha ht i i (a.probe_far hy))
  simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end

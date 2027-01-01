module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Start.Action


/-! The normalized magnetic point has coefficient one. Scaling
its radius only changes the monomial unit, so every step of the
scalar limit already has its limiting value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Start

open Network Network.Flow Filter Finset
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed Group3 bits)
open Flow.Slot (Room Mass point scale)
open Mark.Orbit (turn polarity push push_point)
open Initial.Window (reduced shrink)
open Letter.Packet.Field.Radial (System)
open MeasureTheory Critical
open scoped Topology Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q Δ σ γ : ℝ} {η : Wide}
    {Q : FieldLaw 2} {B : ℕ} {R : Report.Replacement F u Δ σ}
    (h : Room F u η γ) (p : Flow.Slot.Placement F u)
    (ρ : Group3 →* Equiv.Perm A)
local notation "Λ" => (A × Tag.Bits)
local notation "G" => Signed (Fin 2)
local notation "W" => Mass F u


open Initial.Window (encoded)
open QFTInfra.Foundation (Point)

theorem encode_reduced (i : Fin 2) (n : ℕ) :
    encoded Δ (reduced h n (h.centerLeg p i)).val =
      (scale F n).val^Δ • encoded Δ (h.centerLeg p i).val := by
  rw [encoded,encoded,Mark.encode_word,Mark.encode_word]
  change (∏ _ : Fin 1, ((scale F n).val*F.ends.unit.val)^Δ •
      (MvPolynomial.X (i,(scale F n).val • (0 : Point 2)) : Mobius.Table)) =
    _ • ∏ _ : Fin 1, F.ends.unit.val^Δ • (MvPolynomial.X (i,(0 : Point 2)) : Mobius.Table)
  rw [Fin.prod_univ_one,Fin.prod_univ_one,smul_zero,smul_smul,
    Real.mul_rpow (scale F n).property.le F.ends.unit.property.le]

variable [Fintype κ] {g : Initial.Layout F u q} {s : System Q Δ}
    (C : Initial.Reading.Sheet η R g s B) (p : Flow.Slot.Placement F u)
    (hl : ∀ i, R.leg i R.base = spin C.room p Δ i)

theorem scale_test (n : ℕ) (i : Fin 2) :
    N.eval _ (shrink C.room n (spin C.room p Δ i)) (C.test i) =
      (scale F n).val^Δ * N.eval _ (spin C.room p Δ i) (C.test i) := by
  obtain ⟨J,b,D,K,ha,ht,_⟩ := (C.reads i).agreement
  let w := C.room.centerLeg p i
  have hp : Plain w.val := fun _ => rfl
  have hr : Plain (reduced C.room n w).val := fun _ => rfl
  have hu := C.unmarked
  have hu' : b.Printed J D F (Network.Flow.value F.cost F.period_pos C.ordinary η.width) := ht
  have hw : Initial.Reading.Ordinary η (point η w) :=
    fun _ he => he w hp
  rw [spin,map_smul,map_smul,_root_.smul_apply,smul_eq_mul,map_smul,_root_.smul_apply,
    smul_eq_mul,mul_left_comm ((scale F n).val^Δ)]
  refine congrArg (F.ends.unit.val^(-Δ) * ·) ?_
  rw [C.compare hw i n,Initial.Reading.compare_probe (h := C.room) hu (C.probe i)
    (C.reads i).probe hw,Initial.Window.shrink_point]
  rw [Initial.Window.read C.room ha hu' (C.reads i).far (C.reads i).probe _ hr,
    Initial.Window.read C.room ha hu' (C.reads i).far (C.reads i).probe _ hp,
    Initial.Window.observer_integral,Initial.Window.observer_integral,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [w]
  rw [encode_reduced,smul_mul_assoc,map_smul,smul_eq_mul,mul_left_comm]

include hl in
theorem first : R.first R.base (spin C.room p Δ) = 1 := by
  have hb : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  have ht := Initial.scalar_limit R (C.test 0) hb C.pos (spin C.room p Δ) 0 (C.normalized 0)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => ?_)
  rw [← C.replace 0 _ (fixed C.room p Δ),scale_test,← hl,C.normalized,mul_one,
    Flow.Slot.scale_val,Real.inv_rpow (pow_pos F.ratio.property n).le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (pow_pos F.ratio.property n) _).ne']

include hl in
theorem observed [Nonempty A] (a : ℝ) :
    R.scalar Tag.mark R.base (initial (A := A) C.room p a Δ) = a := by
  rw [Report.Replacement.scalar,ContinuousLinearMap.comp_apply,colors,map_smul,
    first C p hl,smul_eq_mul,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Start
end

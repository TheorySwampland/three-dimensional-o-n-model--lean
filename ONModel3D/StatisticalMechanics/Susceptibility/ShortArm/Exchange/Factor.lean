module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange.Mask
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component.Sign
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component.Average
import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Action

/-! Average the axial field over the marked components. The absolute
coordinates give a continuous factor independent of all axial signs,
including on configurations where an open edge has zero weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange

open ExternalField (Profile action)
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open FixedCenter.Large.Sign (flip flip_hidden flip_other unit abs_unit)
open ShortArm.Flag (Bond axis)

open Orbit (turn avg)
open ShortArm.Component (rep)

variable {N : ℕ+} {β : ℝ} {a : Fin N} {R r : ℕ} {w : Profile N}
    {B D : Finset Bond}

def factor (a : Fin N) (w : Profile N) (D : Finset Bond) (σ : Pattern N (box R)) : ℝ :=
  avg fun ε : ↥(box R) → ℤˣ =>
    Real.exp (∑ x : ↥(box R), w x.val a * (unit (ε (rep D x)) * |(σ x).val a|))

theorem isFactor (hr : r < R) (hw : ∀ x, rad x < R → w x a = 0) (D : Finset Bond) :
    Cut.Factor a (box r) (factor (R := R) a w D) where
  cont := by
    unfold factor
    refine Orbit.continuous_avg fun ε => Continuous.rexp ?_
    exact continuous_finsetSum _ fun x _ =>
      continuous_const.mul (continuous_const.mul (ExternalField.Mixed.continuous_component x a).abs)
  pos σ := Orbit.avg_nonneg fun _ => (Real.exp_pos _).le
  blind ε σ := by
    simp only [factor,flip_hidden,abs_mul,abs_unit,one_mul]
  away σ τ he := by
    unfold factor
    apply congrArg avg
    funext ε
    refine congrArg Real.exp (Finset.sum_congr rfl fun x _ => ?_)
    by_cases hx : x.val ∈ box r
    · rw [hw _ ((mem_box_iff.mp hx).trans_lt hr),zero_mul,zero_mul]
    rw [he x hx]

def tilt (a : Fin N) (w : Profile N) (σ : Pattern N (box R)) : ℝ :=
  Real.exp (∑ x : ↥(box R), w x.val a * (σ x).val a)

/-- On the support of a fixed exterior record, a permutation of the
component signs removes the initial signs from the axial field. -/
theorem relabel (hr : r < R) (hw : ∀ x, rad x < R → w x a = 0) (hD : D ⊆ B)
    {σ : Pattern N (box R)} (hσ : Flag.weight β B (axis a σ) D ≠ 0) :
    avg (fun ε => tilt a w (flip a (turn (fixed R r D) D ε) σ)) = factor a w D σ := by
  obtain ⟨δ,hδ⟩ := Component.signs hD hσ
  let f := fun ε => tilt a w (flip a (turn (fixed R r D) D ε) σ)
  refine (Component.avg_mul f δ).symm.trans ?_
  unfold factor
  apply congrArg avg
  funext ε
  unfold f tilt
  refine congrArg Real.exp (Finset.sum_congr rfl fun x _ => ?_)
  rcases (mem_box_iff.mp x.property).eq_or_lt with hx | hx
  · rw [flip_hidden,turn_wall hr _ x hx,Pi.mul_apply,FixedCenter.Large.Sign.unit_mul,
      mul_assoc _ (unit (δ _)), hδ x]
  rw [hw _ hx,zero_mul,zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange
end

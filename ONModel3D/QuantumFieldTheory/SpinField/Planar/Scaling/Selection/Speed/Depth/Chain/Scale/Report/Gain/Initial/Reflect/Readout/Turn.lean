module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Action

/-! Cube and colour symmetry of the true-angle signal of a clump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open Finset Reference Carrier
open Carrier.Spin (carry carryWord cellValue Covariant turn)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site site_add site_box digit)
open Meet.Restart.Tagged.Omit (site_zero)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} {β : Group3 →* Equiv.Perm A} {m : ℕ}

theorem spot_carry (β : Group3 →* Equiv.Perm A) (a : Group3)
    (w : Site → A) (m : ℕ) (i : Site) :
    spot m (carry β a w) (site a.1 i) = carryWord β a m (spot m w i) := by
  funext j
  change β a (w (site a.1⁻¹ (site a.1 i+j.val))) =
    β a (w (i+((digit a.1 m).symm j).val))
  rw [site_add,Spin.site_inverse',map_inv]
  rfl

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p q : Letters A}
    {K : ℕ} {b : Bands K} {j : Fin (K^2+1)} {e : Bool × Bool}
    {T : Word A m → ℝ} {θ δ η : ℝ}

theorem signal_carry (hp : Tier.Symmetric β p) (hq : Tier.Symmetric β q)
    (hT : ∀ a x, T (carryWord β a m x) = T x) (a : Group3) (w : Site → A) :
    signal p q T θ δ η b j e (carry β a w) = signal p q T θ δ η b j e w := by
  unfold signal
  refine flag_congr (alarm_map (site a.1) (site_zero _) ?_ ?_ ?_)
  · intro n i
    rw [Wall.zero_box]
    exact site_box _ _ _
  · intro i _
    simp only [Function.comp_apply,spot_carry,ratio,hp.mass,hq.mass]
  · intro i _
    simp only [Function.comp_apply,spot_carry,hT]

variable [Nonempty A] {ℓ : ℕ} {P : Recovery.Letter.Sensor A 0 ℓ}

/-- The privately averaged alarm is invariant under each simultaneous
change of coordinates and colours. -/
theorem signal_turn (hp : Tier.Symmetric β p) (hq : Tier.Symmetric β q)
    (hT : ∀ a x, T (carryWord β a m x) = T x) (hP : Covariant β (reader P))
    (a : Group3) (σ : Ω) :
    cellValue P (signal p q T θ δ η b j e) (turn a σ) =
      cellValue P (signal p q T θ δ η b j e) σ := by
  refine (Spin.given_carry hP a σ signal_reads.support).trans ?_
  exact MeasureTheory.integral_congr_ae (.of_forall fun w => signal_carry hp hq hT a w)

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

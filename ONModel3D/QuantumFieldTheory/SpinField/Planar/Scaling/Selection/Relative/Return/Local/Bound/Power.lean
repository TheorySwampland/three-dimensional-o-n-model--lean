module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Bound.Power.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Read

/-! Coefficient and finite stationary readings obey the same moment control. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Local.Control (Bound)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}
    (p : Projection z)

theorem coefficient_controlled_pow (hd : d ≤ 3) (hi : Inner v)
    (i : EnergyIndex v d) (b : Fin r →₀ ℕ) (u : Site) (k : ℕ) :
    Controlled ((p.coefficient i b).comp ((shiftMap v.fixed v.homogeneous u - 1)^k)) :=
  Raise.controlled_pow (v := v) (p.controlled hd hi i b) u k

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

def evaluatedDual (L : Dual ℝ (QuotientRing (Fin r) a.drift M)) (i : EnergyIndex v d) :
    Dual ℝ (regular v.fixed) :=
  ∑ b ∈ Jet.box (Fin r) M, L (a.eval M (monomial b 1)) • p.coefficient i b

theorem evaluatedDual_apply (L : Dual ℝ (QuotientRing (Fin r) a.drift M))
    (i : EnergyIndex v d) (x : regular v.fixed) :
    p.evaluatedDual a M L i x = L (a.eval M (p.row i (embed x))) := by
  rw [p.evaluated a M, evaluatedDual, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun b _ => ?_
  have hc (t : ℝ) : a.eval M (C t) = algebraMap ℝ (QuotientRing (Fin r) a.drift M) t :=
    (a.eval M).commutes t
  rw [LinearMap.smul_apply, evaluate_embed, hc, mul_comm, ← Algebra.smul_def, map_smul]
  exact mul_comm _ _

theorem evaluatedDual_controlled (hd : d ≤ 3) (hi : Inner v)
    (L : Dual ℝ (QuotientRing (Fin r) a.drift M)) (i : EnergyIndex v d) :
    Controlled (p.evaluatedDual a M L i) := by
  have hb (b : Fin r →₀ ℕ) : Bound (fun x =>
      ‖L (a.eval M (monomial b 1)) • p.coefficient i b x‖) := by
    have h : Bound (fun x => ‖p.coefficient i b x‖) := p.controlled hd hi i b
    exact (h.smul (norm_nonneg _)).mono fun x => (norm_smul _ _).le
  change Bound (fun x => ‖p.evaluatedDual a M L i x‖)
  refine (Bound.sum (I := Jet.box (Fin r) M) (fun b _ => hb b)).mono fun x => ?_
  simp only [evaluatedDual, LinearMap.sum_apply, LinearMap.smul_apply]
  exact norm_sum_le _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Coordinate
import Mathlib.Tactic.Ring

/-! The Jacobian of the inverse detector coordinates transports the
Euler velocity into the original variables of the center packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Module MvPowerSeries Measured
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet realForm)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

variable {A ι E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}
    {K : Channel c A} {b : Basis ι ℝ E} {P : Pattern A → MvPowerSeries ι ℝ}
    {q : Letters A} {G : ι → MvPowerSeries ι ℝ}

namespace StationaryCoordinates

variable (a : StationaryCoordinates K b P q G) {M n : ℕ}
    (hn : n ≤ M) (ψ : QuotientRing ι a.drift M →ₐ[ℝ] RealJet n)

def arcRead : MvPowerSeries ι ℝ →ₐ[ℝ] Jet ℂ n :=
  ((realForm n).val.comp ψ).comp (a.eval M)

theorem arcRead_apply (p : MvPowerSeries ι ℝ) :
    a.arcRead ψ p = (ψ (a.eval M p)).val := rfl

def arcVelocity : ι → Jet ℂ n :=
  ((Separated.along hn ψ).mapMatrix (a.marker M)).mulVec (Separated.speed ψ)

theorem arc_euler (p : MvPowerSeries ι ℝ) :
    euler n (a.arcRead ψ p) =
      ∑ i, a.arcVelocity hn ψ i * a.arcRead ψ (pderiv i p) := by
  let ρ := ((realForm n).val.comp ψ).comp (read a.drift M)
  have hρ (u : MvPowerSeries ι ℝ) : a.arcRead ψ u = ρ (subst a.inverse u) :=
    congrArg (fun v => (ψ v).val) (atRoot_apply a.centered M u)
  have hm (i j : ι) :
      (Separated.along hn ψ).mapMatrix (a.marker M) i j = ρ (pderiv j (a.inverse i)) := by
    simp only [RingHom.mapMatrix_apply,marker,centerFrame,one_mul,Separated.along,
      AlgHom.toRingHom_eq_coe,Matrix.map_apply,AlgHom.comp_apply,ρ,derivative]
    change (realForm n).val (Separated.evaluate hn ψ (Separated.project a.drift M
      (read a.drift M (pderiv j (a.inverse i))))) = _
    rw [Separated.evaluate_project]
  rw [hρ]
  calc
    _ = ∑ j, ρ (pderiv j (subst a.inverse p)) * Separated.speed ψ j :=
      Cotangent.chain ψ a.experiment.zero hn (subst a.inverse p)
    _ = _ := by
      simp only [real_subst_derivative a.centered,map_sum,map_mul,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [arcVelocity,Matrix.mulVec, dotProduct,hm,hρ,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring

end StationaryCoordinates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end

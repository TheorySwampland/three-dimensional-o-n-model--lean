module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Supply
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! Select a harmonic experiment together with a finite
sequence of mixed separation tests. The marker frequency precedes
the alphabet. Both are independent of the terminal lookup width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics Filter NonGaussian Critical Stress
open Threshold StatisticalMechanics.PhaseDiagram Equator.Window
open Recovery.Letter Recovery.Layer.Match
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {Δ ε η : ℝ} {c : Spacing}

private theorem layout (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε) :
    ∃ (i j : ℕ) (m : ℝ), Nonempty (Cross.Layout ν ε (3^i) (3^j) m) := by
  obtain ⟨a,ha,b,hb,_,_,hg⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  have hreg : ∀ s, Charge.Regular (boxSum ν) (3/2 + a) b⁻¹ s := by
    rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
    exact hg.regular hb
  obtain ⟨q,_,h⟩ := Cross.layouts hν Current.bounded_twist ha (inv_pos.mpr hb) hreg
    (Ramp.Shell.average_free hν) hε
  have ht : Tendsto (fun i : ℕ => (3:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨i,hi⟩ := (ht.eventually (eventually_ge_atTop q)).exists
  obtain ⟨m,hm⟩ := (h _ hi).exists
  obtain ⟨j,hj⟩ := hm.exists
  exact ⟨i,j,m,hj⟩

set_option synthInstance.maxSize 1024 in
theorem select (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ) (hε : 0 < ε) (hη : 0 < η) :
    Selected hν hS p Q Δ c hψ.interior ε η := by
  obtain ⟨i,j,m,⟨X⟩⟩ := layout hν (lt_min hε (half_pos hη))
  obtain ⟨d,hd,hg⟩ := Fit.guard hε
  obtain ⟨e,he⟩ := Fit.budget X hd
  obtain ⟨ξ₀,hξ₀,h⟩ := Fit.surveyed X hν hψ.positive hψ.nonneg Δ e
  refine ⟨e,ξ₀,hξ₀,fun ξ hξ => ?_⟩
  obtain ⟨a,τ,hτ,N,hn,ha,hs⟩ := h ξ hξ
  obtain ⟨U,P,u,b,f,R,ρ,hf,hρ,hR⟩ := Fit.setup hν (min_le_left _ _) hg he hn ha
  have : Nonempty (Degrade.Alphabet (P.power (Piece.Index (3^i))) (3^j)) := (R 0).nonempty
  exact ⟨3^i,3^j,Degrade.Alphabet (P.power (Piece.Index (3^i))) (3^j),_,_,_,_,f,R,b,hf.fitted,ρ,
    hρ,hR,min τ b,lt_min hτ hf.fitted.margin,hf.supply hν hS hp hQ hΔ hc hψ.interior
      (min_le_right _ _) (min_le_right _ _) (hs.mono (min_le_left _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end

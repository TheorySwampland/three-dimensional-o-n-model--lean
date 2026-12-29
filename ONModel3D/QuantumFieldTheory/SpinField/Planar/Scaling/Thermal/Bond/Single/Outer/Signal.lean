module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Orientation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Residual

/-! A single transverse calibration and cofinal lattice overlap recover
all integer annulus readings on the same normalized magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {a Δ d : ℝ} {X : Pulse} {v : Magnetic Q}
variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Uniqueness.Realizes ν S f u Q) (hs : Scales Q Δ)
include hν hS hf h hs

def signal (X : ℕ → Pulse) (hQ : HasProducts Q) (hi : Invariant Q) (k : ℝ) :=
  Tendsto (fun m => limUnder atTop fun n =>
    ⟪(X m).value hQ,motion hi ((X n).value hQ)⟫_ℝ) atTop (𝓝 (k^4))

theorem wall (hd : 0 < d) (ha : 0 < a) (hx : X.supported a)
    (hp : X.pair.Admissible) (hg : 0 < X.gain)
    (hl : Tendsto (fun m => predict (1/4) ((X.chain Δ d m).value
      (integrableWords_of_limit h.limit))) atTop (𝓝 v)) (hn : ‖v‖ = 1)
    (ht : signal (X.chain Δ d) (integrableWords_of_limit h.limit) (invariant hν hS h.limit.1)
      ((1/2:ℝ)^d))
    (hr : Barrier.Saturated ν hS f Q (X.chain Δ d)) :
    ∃ T : Template, Integer (T.annulus Δ) ν hS f Q ∧
      ∀ {u}, ∀ h : Uniqueness.Realizes ν S f u Q, Reading h hS T Δ ((1/2:ℝ)^d) := by
  have hi := invariant hν hS h.limit.1
  have hy := X.shrinks (Δ := Δ) d hx ha
  have hv := Collar.limit hν hS hf h hs hy hl
  have he := estimate hs hn hl
  have hm := mixed hv hn hl
  have ht' : ⟪v,motion hi v⟫_ℝ = ((1/2:ℝ)^d)^4 :=
    tendsto_nhds_unique (transverse he hv hn hm hi hy) ht
  have hF : Face hs (integrableWords_of_limit h.limit) v ((1/2:ℝ)^d) :=
    ⟨hv,hn,adjacent hs he hv hn hm,fun _ => ht',
      oriented hs hd hv hn hl hi ha hx hp hg (ht'.symm ▸ by positivity)⟩
  exact Germ.wall (Barrier.free hν hS hf) hν hF hy hm he (hr.residual hν hf hs hy hl hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end

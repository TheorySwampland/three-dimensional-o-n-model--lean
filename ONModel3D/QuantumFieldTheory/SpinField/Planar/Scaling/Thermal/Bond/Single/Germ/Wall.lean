module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Layout

/-! Choose one annular pair of bounded tests for the whole
experiment. Fixed-scale magnetic convergence and the orthogonal
residual are enough for the two lattice readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {v : Magnetic Q} {X : ℕ → Pulse} {hQ : HasProducts Q} {Δ k : ℝ}

theorem wall (hb : Barrier ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    {hs : Scales Q Δ} (hv : Face hs hQ v k) (hx : Shrinks X)
    (hm : Tendsto (fun m => ⟪(X m).value hQ,v⟫_ℝ) atTop (𝓝 1))
    (he : Estimate X hQ) (hr : Residual ν hS f Q X) :
    ∃ T : Template, Integer (T.annulus Δ) ν hS f Q ∧
      ∀ {u}, ∀ h : Uniqueness.Realizes ν S f u Q, Reading h hS T Δ k := by
  obtain ⟨T,n,ht,hc,hl,hp⟩ := layout hv.1 hv.2.1 hx hm
  exact ⟨T,hb.integer hν hx he hr ht hc Δ,fun h => hv.reading hν h hl hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end

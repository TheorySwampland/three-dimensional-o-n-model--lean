module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Limit

/-! Strong convergence of fixed magnetic pulses conditioned outside
the quarter-radius ball. The radius in the limit is the exact one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {b Δ : ℝ} {X : Pulse}
    {hQ : HasProducts Q}

def lattice (ν : State) (hS : IsRawField S) (f : RealTest) (X : Pulse)
    (n : ℕ) (hn : 0 < n) :=
  predicted ν (width 1 n) (X.actual ν hS f (reciprocal n hn))

theorem converges (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (ht : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q)
    (sc : Scales Q Δ) (hs : X.supported b) (hb : 0 < b) (hb' : b < 1/8) :
    Strong hS f hu (fun i => lattice ν hS f X (u i) (hu i))
      (Outer.predict (1/4) (X.value (integrableWords_of_limit hl))) :=
  pulse hν hS hf ht hl hs hb hb' fun _ hB => Outer.near sc hB

theorem norm_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (ht : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q)
    (sc : Scales Q Δ) (hs : X.supported b) (hb : 0 < b) (hb' : b < 1/8) :
    Tendsto (fun i => ‖lattice ν hS f X (u i) (hu i)‖) atTop
      (𝓝 ‖Outer.predict (1/4) (X.value (integrableWords_of_limit hl))‖) :=
  (converges hν hS hf ht hl sc hs hb hb').norm hl.1

theorem sequence (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (ht : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q)
    (sc : Scales Q Δ) {X : ℕ → Pulse} (hx : Shrinks X) :
    ∀ᶠ m in atTop, Strong hS f hu (fun i => lattice ν hS f (X m) (u i) (hu i))
      (Outer.predict (1/4) ((X m).value hQ)) := by
  filter_upwards [hx _ (by norm_num : (0:ℝ) < 1/8)] with m hm
  obtain ⟨b,hb,hb',hs⟩ := hm
  exact converges hν hS hf ht hl sc hs hb hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Clock
import Mathlib.Tactic.Positivity

/-! Pull both finite tests back to the modular disk. Only the two unweighted scalar comparisons remain to establish the interval estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation

open Filter Real Set Metric
open Refined.Dyadic (step)
open Boost.Collar (gap)
open scoped Topology

variable {L b r t A P Z : ℝ} {j : ℕ}

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Surface (State)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω y : H} {f : H → ℝ}
    {s κ δ i o : ℝ} {c : ℂ}

local notation "W" => placed (planeNet G.net) s

open UniqueCFT.Modular (unitary)
open UniqueCFT.Entropy.Pulse (planeNet_monotone)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Thermal.Dose.Transport.Physical (disc disk)

variable {U : Motion H} {N : Set ℂ → VonNeumannAlgebra H} {S : StandardSubspace H}
    {X : Row.self (N (disc 1))} {Y : Row.self (N (disc 1)).commutant}
    {a : ℝ → ℂ} {ε : ℝ}

theorem interval (hU : U G.vacuum = G.vacuum) (hN : ∀ r, N (disc r) = disk G r)
    (hm : ∀ r : ℝ, 0 < r → conjugate U (planeNet G.net (ball 0 r)) = W (ball c (b*r)))
    (h : Data G y s κ t c b j L i o f P)
    (hX : ∀ v ∈ Icc (-L) L,
      ‖(Cap.Local.response (F W G.vacuum c b i o f) G.vacuum
        (U (unitary S (-v) (X.val G.vacuum))) : ℂ) - a v‖ ≤ ε)
    (hY : ∀ v ∈ Icc (-L) L,
      ‖(Cap.Local.response (J W G.vacuum c b i o f) G.vacuum
        (U (unitary S (-v) (Y.val G.vacuum))) : ℂ) - a v‖ ≤ ε) :
    Central.Interval N G.vacuum S a X Y L P 31 ε := by
  let B := planeNet G.net (ball 0 (radius L))
  let C := planeNet G.net (ball 0 (1/radius L))
  have hb := hm _ h.range.1
  have hc := hm _ (one_div_pos.mpr h.range.1)
  rw [mul_one_div] at hc
  refine ⟨B,C,fun z => F W G.vacuum c b i o f (U z),fun z => J W G.vacuum c b i o f (U z),
    ?_,?_,cyclic hU hb h.small,cyclic hU (dual hb) h.smallDual,
    cyclic hU hc h.large,cyclic hU (dual hc) h.largeDual,
    test hU (dual hb) h.rearTest,test hU hc h.frontTest,fun z hz => common hU hb hc h.same hz,?_,?_⟩
  · rw [hN,← Coefficient.disk_eq]
    exact planeNet_monotone _ (ball_subset_ball h.inner)
  · rw [hN,← Coefficient.disk_eq]
    exact planeNet_monotone _ (ball_subset_ball h.outer)
  · intro v hv
    rw [Truncation.response hU]
    exact hX _ hv
  intro v hv
  rw [Truncation.response hU]
  exact hY _ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end

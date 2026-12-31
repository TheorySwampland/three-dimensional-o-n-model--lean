module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Bend.Self
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.WardSpecial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Clock
import Mathlib.Tactic.Positivity

/-! The special Ward identity paired with the same scalar.
The two plane readings are taken at height one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Stress.Fixed (Observable IsScalarProbe)
open Stress.WardFlux (specialField)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Equator.Peak.Wall (terminal)
open Equator.Peak.Wall.Width (Reading)
open Radial.Forecast (physical physical_planes)
open scoped Topology InnerProductSpace

open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open WallFilter.Cone (fall)
open WallFilter.Ray (bend)
open UniqueCFT.Entropy.Pressure (heat)
open Critical.Interaction (Conformal)

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Z : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Z
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    (K : Column g) {X : ℕ → Observable}

local notation "J₀" => inversion d.speed
local notation "l₀" => scaling d.speed
local notation "p₀" => heat d.space.clock
local notation "C₀" => Axis.Purity.frame hν hW g.tends (realizes hν g.large hW g.speed d.heated I hI)

set_option maxHeartbeats 1600000 in
theorem self_zero (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Mixed.Scalar u t X) {x : Hilbert hν (nested_le u hW) g.tends}
    (hl : Label C₀ (terminal ∘ t) (value_embedding d.heated I hI) J₀ l₀ p₀ X 3 x) :
    (⟪bend J₀ l₀ p₀ 1 (fall J₀ l₀ p₀ x),bend J₀ l₀ p₀ 1 x⟫_ℂ).re = 0 := by
  obtain ⟨M,hM,hx'⟩ := hx.price
  let b := (1:ℝ)/4194304
  let D := (1:ℝ)/65536
  have hb : 0 < b := by unfold b; norm_num
  have hD : 32*b < D := by unfold b D; norm_num
  have hR : (2:ℝ)^14*D < 1 := by unfold D; norm_num
  have hr := radius_limit (Equator.Peak.Wall.tendsto_terminal.comp g.tends) hb
  have hA := div_pos hM (pow_pos hb 3)
  have hX := hx' b hb
  have hg := Radial.Forecast.generator_of_physical g c hn hW d I hI (Pole.step g) K hc hpos
    hb hr hA hX D 1 hD hR
  have hY : ∀ᶠ i in u, IsScalarProbe (X i) := by
    filter_upwards [hx.symmetry,hX] with i hi hp
    exact ⟨hp.1,⟨_,hp.2.1⟩,hi.invariant⟩
  have hz := special g c hn hW d I hI K hP hx hb hr hA hX D 1 hD hR
    hl.unit hb hr hX (by unfold b; norm_num) hY 2
  exact Pole.self_test (Radial.Forecast.physical g c hn hW d I hI (Pole.step g) K hb hr hA hX)
    (WallFilter.levels_of_heated d.heated) (WallFilter.Cone.branch d.space.clock_continues)
    (by change 256*b < 1; unfold b; norm_num) hl hg hz


open Thermal.Exclusion.Delete.Exterior.Shell (velocity)

variable (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ) (hpos : ∀ i, 0 < terminal (t i))
    {r : ℕ → ℕ} {b A : ℝ} (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/terminal (t i)) u (𝓝 b))
    (hA : 0 < A) (hX : Priced ↑u r X A)

local notation "E₀" => Radial.Forecast.physical g c hn hW d I hI (Pole.step g) K hb hr hA hX

include hc hpos

set_option maxHeartbeats 1200000 in
theorem zero_of_fall (D R : ℝ) (hD : 32*b < D) (hR : 2^14*D < R)
    {x : Hilbert hν (nested_le u hW) g.tends} {n : ℕ}
    (hl : Label C₀ (terminal ∘ t) (value_embedding d.heated I hI) J₀ l₀ p₀ X n x)
    (hf : fall J₀ l₀ p₀ x = 0) (y : Hilbert hν (nested_le u hW) g.tends) :
    charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y) (Thermal.Exclusion.Delete.Exterior.Shell.velocity 1) (enlarge D) = 0 :=
  Pole.vanishing E₀ (WallFilter.levels_of_heated d.heated) (WallFilter.Cone.branch d.space.clock_continues)
    hD hR hl (Radial.Forecast.generator_of_physical g c hn hW d I hI (Pole.step g) K hc hpos
      hb hr hA hX D R hD hR) hf y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end

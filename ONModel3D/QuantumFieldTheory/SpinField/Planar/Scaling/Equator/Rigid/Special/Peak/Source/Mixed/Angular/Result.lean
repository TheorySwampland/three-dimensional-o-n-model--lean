module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Vanish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Diagonal.Positive

/-! The two temporal rotations have zero charge at a cubic scalar.
The second special charge is tested on one actual secant family
whose length is independent of the remote observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Equator.Peak.Wall (terminal)
open Equator.Peak.Wall.Width (Reading)
open scoped Topology InnerProductSpace
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Delete.Exterior (System)
open WallFilter.Cone (fall)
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
local notation "j₀" => value_embedding d.heated I hI
local notation "S₀" => motion d.stage d.heated I hI
local notation "H₀" => Hilbert hν (nested_le u hW) g.tends

open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Radial.Forecast (physical)

variable (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) {k : ℕ} {B₀ : ℝ} (hs : System
      (Axis.Purity.frame hν hW g.tends (realizes hν g.large hW g.speed d.heated I hI))
      (motion d.stage d.heated I hI) (terminal ∘ t) k B₀)
    {r p : ℕ → ℕ} {b A v B : ℝ} {Y : ℕ → Observable}
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/terminal (t i)) u (𝓝 b))
    (hA : 0 < A) (hX : Priced ↑u r X A)

local notation "E₀" => Radial.Forecast.physical g c hn hW d I hI (Flux.Pole.step g) K hb hr hA hX

include hc hpos hP hx hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem rotate (D R : ℝ) (hD : 32*b < D) (hR : 2^14*D < R)
    {y : H₀} (hy : Reading (E₀).C (E₀).N (E₀).j Y R y)
    (hv : 0 < v) (hp : Tendsto (fun i => (p i:ℝ)/terminal (t i)) u (𝓝 v))
    (hB : 0 < B) (hprice : Priced ↑u p Y B) (hsmall : 32*v ≤ R)
    (i : Fin 3) (hi : i ≠ 2) :
    charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y)
      (fun x => x 2 • Pi.single i 1 - x i • Pi.single 2 1) (enlarge D) = 0 := by
  obtain ⟨hkx,m,hm,hm',hz,hkz⟩ := vanish g c hn hW d I hI K hc hpos hP hx hs i hi
    (fun G => Diagonal.positive hi hν g.tends hx G) D R hR
  exact Torque.rotate (m := m) g c hn hW d I hI K hx.price hb hr hA hX D R hD hR hy hv hp hB hprice
    hsmall i hi hm hm' hz (hkx hb hr hA hX hD) (fun ha hs hM hZ h₀ => hkz ha hs hM hZ h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end

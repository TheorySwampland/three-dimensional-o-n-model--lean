module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Gradient
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar

/-! On the original sequence, the scalar and one fixed tangential
secant both have zero special charge. The choice of test vector and
of the two observation radii remains free. -/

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

open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Radial.Forecast (physical)

def Silent (D R : ℝ) (Y : ℕ → Observable) : Prop :=
  ∀ {b : ℝ} {r : ℕ → ℕ} {A : ℝ} (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/terminal (t i)) u (𝓝 b))
    (hA : 0 < A) (hY : Priced ↑u r Y A), 32*b < D → ∀ y : H₀,
    charge ((Radial.Forecast.physical g c hn hW d I hI (Flux.Pole.step g) K hb hr hA hY).response R
      (Fin.elim0 : Fin 0 → Mark) 0 y) (Thermal.Exclusion.Delete.Exterior.Shell.velocity 1) (enlarge D) = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem vanish (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) {k : ℕ} {B : ℝ} (hs : System C₀ S₀ (terminal ∘ t) k B)
    (i : Fin 3) (hi : i ≠ 2)
    (hp : ∀ A : Table u ν t X,
      Angle.LocalPositive (fun z => (A.H 2 ![none,none] (pair i (1-z) (1+z)) : ℂ)))
    (D R : ℝ) (hR : 2^14*D < R) :
    Silent g c hn hW d I hI K D R X ∧
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧
      Tendsto (fun n => (m n:ℝ)/terminal (t n)) u (𝓝 0) ∧
      PowerPrice u (terminal ∘ t) (secant (terminal ∘ t) m X i) 4 ∧
      Silent g c hn hW d I hI K D R (secant (terminal ∘ t) m X i) := by
  obtain ⟨m,hm,hm',hz,w,hw,hf⟩ := gradient_of_diagonal g c hn hW d I hI K
    hc hpos hP hx hs i hi hp
  refine ⟨?_,m,hm,hm',hz,?_⟩
  · have he := Equator.Peak.Wall.Width.physical_evolution c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale d.space d.speed d.stage d.heated I hI (Flux.Pole.step g)
    obtain ⟨x,hl⟩ := hx.price.label he hs Current.bounded_twist
      (Equator.Peak.Wall.tendsto_terminal.comp g.tends)
    have h₀ := scalar_fall g c hn hW d I hI K hc hpos hP hx hl
    intro b r A hb hr hA hX hD
    exact Flux.zero_of_fall g c hn hW d I hI K hc hpos hb hr hA hX D R hD hR hl h₀
  intro b r A hb hr hA hX hD
  exact Flux.zero_of_fall g c hn hW d I hI K hc hpos hb hr hA hX D R hD hR hw hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end

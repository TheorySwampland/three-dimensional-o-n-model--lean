module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar

/-! A single choice of a submacroscopic secant gives a degree-four
label annihilated by the temporal lowering. Both the original and
the differentiated labels live in the same physical Hilbert space. -/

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem gradient_of_diagonal (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) {k : ℕ} {B : ℝ} (hs : System C₀ S₀ (terminal ∘ t) k B)
    (i : Fin 3) (hi : i ≠ 2)
    (hp : ∀ A : Table u ν t X,
      Angle.LocalPositive (fun z => (A.H 2 ![none,none] (pair i (1-z) (1+z)) : ℂ))) :
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧
      Tendsto (fun n => (m n:ℝ)/terminal (t n)) u (𝓝 0) ∧
      PowerPrice u (terminal ∘ t) (secant (terminal ∘ t) m X i) 4 ∧
      ∃ w : H₀, Label C₀ (terminal ∘ t) j₀ J₀ l₀ p₀ (secant (terminal ∘ t) m X i) 4 w ∧
        fall J₀ l₀ p₀ w = 0 := by
  have ht := Equator.Peak.Wall.tendsto_terminal.comp g.tends
  have he := Equator.Peak.Wall.Width.physical_evolution c hν g.raw g.vanishing g.limit hn
    g.large hW g.speed g.scale d.space d.speed d.stage d.heated I hI (Flux.Pole.step g)
  have htw := Current.bounded_twist
  obtain ⟨x,hl⟩ := hx.price.label he hs htw ht
  have hz := scalar_fall g c hn hW d I hI K hc hpos hP hx hl
  obtain ⟨m,hm,hm',hZ⟩ := fourth htw ht hx.price
  obtain ⟨w,hw⟩ := (hZ i).label he hs htw ht
  refine ⟨m,hm,hm',hZ i,w,hw,?_⟩
  obtain ⟨A⟩ := table hν htw g.tends hx.price
  have hslide := WallFilter.Shift.physical hν hW g.tends
    (realizes hν g.large hW g.speed d.heated I hI) (Flux.Pole.step g)
  obtain ⟨hd,hd'⟩ := Radial.primary_dimension hν g.raw g.probe hP
  have hr := grid_circles c hν g.raw g.probe g.vanishing g.limit hn g.large hW
    g.speed g.scale d g.cluster hd hd'
  exact direction (j := j₀) hν g.tends htw hx A hslide hi d.space d.speed hr
    (WallFilter.levels_of_heated d.heated) hm hm' hl hw hz (hp A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end

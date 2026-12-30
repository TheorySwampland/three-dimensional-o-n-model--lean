module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.System

/-! Realize the heat of the physical fiber by lattice advances at all
positive times. A measured shell system consequently gives the entire
plane and radial data at one grid, with constants specific to that grid. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Selection.Threshold (Fiber)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Delete.Exterior (System Shell.Flux.Measured)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Equator.Loop.Time
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Dilation (Space Speed Reality.plane Dilates dilation)
open Equator.Rigid.Special.Axis.Purity (frame frame_heat)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

/-- A realization of the terminal system with physical heat and dilation. -/
structure Model (u : Ultrafilter ℕ) (M : ℕ → ℕ) where
  P : Fiber.{0,0}
  [complete : CompleteSpace P.E]
  H : Type
  [normed : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℂ H]
  C : Frame P (u : Filter ℕ)
  S : Thermal.Exclusion.Delete.Exterior.Motion P
  j : P.E → H
  J : Conjugation H
  l : Flow (Motion H)
  p : ℝ → H →L[ℂ] H
  k : ℕ
  A : ℝ
  evolution : Evolution C S M j J l p
  system : System C S M k A

attribute [instance] Model.complete Model.normed Model.innerSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "j₀" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net (Light.Plane.realize hν v₀ τ) N j₀
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "Θ" => Reality.plane hν v₀ τ

theorem physical_evolution {V : ℝ → Motion (Hilbert hν v₀ τ)} (S₀ : Space G T V) (h : Speed G T) {m}
    (S₁ : Stage N D₀ (upper hν hW τ) Ω (inversion h) Θ (scaling h) (heat S₀.clock))
    (q : Heated N D₀ (upper hν hW τ) Θ (unitRadial (inversion h) (scaling h) (heat S₀.clock)) m)
    (I : Submodule ℂ (Hilbert hν v₀ τ)) (hI : IsClosed (I : Set (Hilbert hν v₀ τ)))
    {M : ℕ → ℕ} (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1)) :
    Evolution (frame hν hW τ (realizes hν hu hW ht q I hI)) (motion S₁ q I hI)
      M (value q I hI) (inversion h) (scaling h) (heat S₀.clock) := by
  refine ⟨S₁.heats,value_norm q I hI,value_terminal S₁ q I hI,?_⟩
  intro s hs z
  let w := lift q I hI (heat S₀.clock s) (q.real_keeps (S₁.heat _ hs.le)) z
  have hw : value q I hI w = heat S₀.clock s (value q I hI z) := value_lift q I hI _ _ z
  refine ⟨w,hw,fun n hn' => ?_⟩
  rw [heat_time hν hS ha hl hn hu hW ht he S₀ hs.le] at hw
  exact Thermal.Exclusion.Delete.Exterior.Motion.change_time
    (frame_heat hν hW τ (realizes hν hu hW ht q I hI) hs hw)
    (Axis.Purity.Plate.scale_atTop τ hM) hs (Axis.Purity.Plate.count_ratio hM hs τ) hn'

theorem physical_model {V : ℝ → Motion (Hilbert hν v₀ τ)} (S₀ : Space G T V) (h : Speed G T) {m}
    (S₁ : Stage N D₀ (upper hν hW τ) Ω (inversion h) Θ (scaling h) (heat S₀.clock))
    (q : Heated N D₀ (upper hν hW τ) Θ (unitRadial (inversion h) (scaling h) (heat S₀.clock)) m)
    (I : Submodule ℂ (Hilbert hν v₀ τ)) (hI : IsClosed (I : Set (Hilbert hν v₀ τ)))
    {M : ℕ → ℕ} (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1))
    (hB : Current.BoundedTwist) (hd : Dilates G T (dilation h.future))
    {c : ℝ} (hc : 0 ≤ c) (hs : ∀ᶠ k in atTop,
      Shell.Flux.Measured (frame hν hW τ (realizes hν hu hW ht q I hI)) (motion S₁ q I hI) M c k) :
    Nonempty (Model U M) := by
  obtain ⟨A,_,hA⟩ := physical_system r hν hS ha hl hn hu hW ht he hB S₀ h hd S₁ q I hI hM hc hs
  obtain ⟨k,hk⟩ := hA.exists
  exact ⟨{ P := fiber q I hI
           H := Hilbert hν v₀ τ
           C := frame hν hW τ (realizes hν hu hW ht q I hI)
           S := motion S₁ q I hI
           j := value q I hI
           J := inversion h
           l := scaling h
           p := heat S₀.clock
           k := k
           A := A
           evolution := physical_evolution r hν hS ha hl hn hu hW ht he S₀ h S₁ q I hI hM
           system := hk }⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
end

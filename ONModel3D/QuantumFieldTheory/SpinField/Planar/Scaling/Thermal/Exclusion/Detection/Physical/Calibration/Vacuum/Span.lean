module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum.Bin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Factors

/-! A single conditional column suffices to approximate the actual
vacuum by a finite partition at each prescribed accuracy. The inputs
of the localized column operators have uniformly bounded total norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Loop.Time.Light.Plane (nested nested_le Hilbert realize origin localNet)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Product.Reset
open Planar.Recovery.Plane.Arm.Law (root bits reference Words)
open Planar.Recovery.Plane.Arm.Collar (pairVector Reads predicted)
open Planar.Recovery.Plane.Hole (Reading)
open scoped Classical Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ}

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "J" => Equator.Loop.Time.Light.Plane.realize hν v₀ τ
local notation "Ω" => Equator.Loop.Time.Light.Plane.origin hν v₀ τ

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk.Cone (Realizes Member)
open Positive.Disk.Split (Mask Column actual)
open Thermal.Exclusion.Detection.Positive (size)
open Scale (shell)

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) (ht.mono_left hu)}
    {M : ℕ → ℕ} {b : ℝ} {o : P.E}
    (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1))
    (hb : 0 < b) (hd : ∀ i, 1 ≤ size b (M i))

local notation "Θ" => Equator.Rigid.Special.Axis.Dilation.Reality.plane hν v₀ τ


open Positive.Disk.Gibbs (Bin)

def Spans {d : ℕ → ℕ} {D : ∀ i, Mask (d i)} (F : Frame P (U : Filter ℕ))
    (hd : ∀ i, 1 ≤ d i) (w : ∀ i, Column (D i)) : Prop :=
  ∀ ε > (0:ℝ), ∃ (m : ℕ) (B : ∀ i, Bin (D i) (Fin m)) (v : Fin m → ℕ → State) (L : ℝ),
    0 ≤ L ∧ Positive.Disk.Gibbs.Magnetic F B ∧ ∀ᶠ i in U, (∑ k, ‖v k i‖) ≤ L ∧
      dist Positive.Disk.origin (∑ k, (B i).operator k (actual (hd i) (w i).project (v k i))) ≤ ε

include r hν hS ha hl hn hu hW ht he hM hb in
theorem spans (e : Layout.Drawing ρ ν μ π G a b X Y)
    (c : Coordinates (P := P) hν hW (τ) F j)
    (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j)
    (ho : j o = Ω) {w : ∀ i, Column (shell t X i (size b (M i)))}
    (hw : ∀ x v, Realizes F v x →
      Ultra.operator V (reset a X (X ∪ Y)ᶜ (Annulus.hole_ring X Y)) (J (j x)) = J (j x) →
        Realizes F (fun i => actual (hd i) (w i).project (v i)) x) :
    Spans F hd w := by
  intro ε hε
  obtain ⟨m,u,s,C,_,hp,hu',hs,hε'⟩ :=
    approximation r hν hS ha hl hn hu hW ht he e.exhaust (half_pos hε)
  obtain ⟨B,hB⟩ := bins hν hu hW ht he hM hb e hp hu'
  choose v y hv hy hy' using fun k =>
    strong_product r hν hS ha hl hn hu hW ht he hd e.exhaust c hj (hu' k) (hB k)
      (w := w) hw (hs k)
  have hlim := distance_limit c hj ho hy C
  simp only [hy',pairVector] at hlim
  obtain ⟨L,hL,hbound⟩ := sum_bound fun k => (hv k).scale C
  refine ⟨m,B,fun k i => C • v k i,L,hL,fun k => ?_,?_⟩
  · simpa only [Bin.operator_apply] using
      preserves r hν hS ha hl hn hu hW ht he e.exhaust c hj (hu' k) (hB k)
  filter_upwards [hbound,hlim.eventually_le_const (hε'.trans_lt (half_lt_self hε))] with i hi he
  refine ⟨hi,?_⟩
  simpa only [map_smul,Finset.smul_sum] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum
end

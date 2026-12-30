module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Apply the thermal test and the measured exterior system on one
physical plane. The price and power are independent of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical Filter MeasureTheory NonGaussian Stress.Fixed StatisticalMechanics
open Stiffness.Markov (reindex)
open Planar.Recovery.Plane (Realization face space)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Strong.Mesh (field)
open Eliminate.Origin.Outside (turn)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (nested_le Hilbert toWhole family)
open Equator.Rigid.Special.Axis.Purity (frame frame_local)
open Equator.Peak.Wall.Width (physical_evolution)
open Equator.Peak.Wall.Width.Intrinsic (physical_grid)
open Thermal.Exclusion.Delete.Exterior (System)
open Thermal.Exclusion.Delete.Exterior.Shell.Flux (Measured)
open Thermal.Exclusion.Detection.Mixing (Priced factor)
open Thermal.Dose.Transport.Physical (realizes motion fiber value regular unit_step
  physical_plates frame_positive scale_top scale_ratio)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open scoped Topology

variable {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {Q : FieldLaw 2}
    {p : RealTest} {a : ℕ → Spacing} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure Q π G (fun i => field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (d : Surface c hν hS ha hl hn hu hW ht he)
    {N r k : ℕ → ℕ} {A M Z b u q : ℝ} {m : ℕ}

local notation "τ" => ht.mono_left hu
local notation "v₀" => nested_le U hW
local notation "H₀" => Hilbert hν v₀ τ
local notation "J₀" => j c hν hS ha hl hn hu v₀ ht he

/-- The shell observations and the thermal tests on a common fiber. -/
def Tested (N : ℕ → ℕ) (M : ℝ) (m : ℕ) : Prop :=
  ∃ (I : Submodule ℂ H₀) (hI : IsClosed (I : Set H₀)),
    Measured (frame hν hW τ (realizes hν hu hW ht d.heated I hI))
      (motion d.stage d.heated I hI) N M m ∧
    Uniqueness.Checks ν S p Q (fiber d.heated I hI)

/-- The analytic form of the shell estimate, on the same physical
fiber as all tests of the nonmagnetic levels. -/
def Equipped (N : ℕ → ℕ) (A : ℝ) (m : ℕ) : Prop :=
  ∃ (I : Submodule ℂ H₀) (hI : IsClosed (I : Set H₀)),
    System (frame hν hW τ (realizes hν hu hW ht d.heated I hI))
      (motion d.stage d.heated I hI) N m A ∧
    Uniqueness.Checks ν S p Q (fiber d.heated I hI)

variable (I : Submodule ℂ (Hilbert hν (nested_le U hW) (ht.mono_left hu)))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) (ht.mono_left hu))))
local notation "V" => realizes hν hu hW ht d.heated I hI
local notation "T" => frame hν hW τ V
local notation "L" => motion d.stage d.heated I hI

theorem on_grid (hN : Tendsto (fun i => (N i:ℝ) / Real.exp (t i)) U (𝓝 1))
    (hk : 4 ≤ m) (h : Uniform M A m) (hM : Measured T L N M m) :
    System T L N m A := by
  have h₀ : Tendsto (fun i => Real.exp (-(t i)) * (N i:ℝ)) U (𝓝 1) :=
    hN.congr fun i => by rw [Real.exp_neg,div_eq_inv_mul]
  refine h (scale_top τ one_pos h₀) (regular d.stage d.heated I hI)
    (frame_positive hν hu hW ht d.heated I hI) (unit_step d.stage d.heated I hI)
    (physical_plates c hν hS ha hl hn hu hW ht he d.space d.speed d.dilates d.stage
      d.heated I hI hN) hM ?_
  intro s hs r' hr
  have h₁ := scale_ratio hN hr
  exact frame_local hν hW τ V hs (scale_top τ hs h₁) h₁ hk

theorem equip (hN : Tendsto (fun i => (N i:ℝ) / Real.exp (t i)) U (𝓝 1))
    (hk : 4 ≤ m) (h : Uniform M A m) (hs : Tested c hν hS ha hl hn hu hW ht he d N M m) :
    Equipped c hν hS ha hl hn hu hW ht he d N A m := by
  obtain ⟨I,hI,hM,hc⟩ := hs
  exact ⟨I,hI,on_grid c hν hS ha hl hn hu hW ht he d I hI hN hk h hM,hc⟩

theorem estimate_of_system (hN : Tendsto (fun i => (N i:ℝ) / Real.exp (t i)) U (𝓝 1))
    (hp : p ≠ 0) (htest : Equipped c hν hS ha hl hn hu hW ht he d N A m)
    (hheat : Uniqueness.ThermalInput ν S p hS) (hg : CommonGap Q q) (hq : 0 ≤ q)
    (hb : 0 < b) (hmb : factor m*b ≤ 2)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) U (𝓝 b))
    (X : ∀ i, Eliminate.Wall.Test (r i)) (hz : 0 < Z)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ Z)
    (hfar : 2/b < u) (hk : Tendsto (fun i => (k i:ℝ)/N i) U (𝓝 (u*b)))
    (v : Ultra.sections (family ν)) (y : H₀)
    (hy : toWhole hν hW τ y = Ultra.vector U v)
    (hv : ∀ᶠ i in atTop, ⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
      (ν.toMeasure[(X i).val ∘ reindex (turn (k i)) | face] σ : ℂ)) :
    ∃ z : space Q, ‖y - J₀ z‖ ≤ A*Z*(2/b/u)^q := by
  obtain ⟨I,hI,hs,hc⟩ := htest
  have hevo := physical_evolution c hν hS ha hl hn hu hW ht he d.space d.speed d.stage
    d.heated I hI hN
  have hf := hg.floor hν hS hp hheat (physical_grid c hν hS ha hl hn hu hW ht he)
    d.space d.speed d.heated I hI hc
  have h₀ : Tendsto (fun i => Real.exp (-(t i)) * (N i:ℝ)) U (𝓝 1) :=
    hN.congr fun i => by rw [Real.exp_neg,div_eq_inv_mul]
  have hp' : Priced (U : Filter ℕ) r (fun i => (X i).val) Z :=
    (hx.filter_mono hu).mono fun i hi => ⟨(X i).property.1,(X i).property.2,hi⟩
  have hB := d.model c hν hS ha hl hn hu hW ht he hp
  obtain ⟨x,hread,hz'⟩ := contract d.stage d.geometric d.heated hB I hI hf hq
    hevo hs Current.bounded_twist (scale_top τ one_pos h₀) hb hr hz hp' hmb hfar
  have hy' := read_vector hν hu hW τ (realizes hν hu hW ht d.heated I hI)
    (X := fun i => (X i).val) (fun i => (X i).property.1) hk hy hv hread
  exact hy'.symm ▸ hz'

theorem estimate (hN : Tendsto (fun i => (N i:ℝ) / Real.exp (t i)) U (𝓝 1))
    (hp : p ≠ 0) (htest : Tested c hν hS ha hl hn hu hW ht he d N M m)
    (hheat : Uniqueness.ThermalInput ν S p hS) (hg : CommonGap Q q) (hq : 0 ≤ q)
    (hm : 4 ≤ m) (h : Uniform M A m) (hb : 0 < b) (hmb : factor m*b ≤ 2)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) U (𝓝 b))
    (X : ∀ i, Eliminate.Wall.Test (r i)) (hz : 0 < Z)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ Z)
    (hfar : 2/b < u) (hk : Tendsto (fun i => (k i:ℝ)/N i) U (𝓝 (u*b)))
    (v : Ultra.sections (family ν)) (y : H₀)
    (hy : toWhole hν hW τ y = Ultra.vector U v)
    (hv : ∀ᶠ i in atTop, ⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
      (ν.toMeasure[(X i).val ∘ reindex (turn (k i)) | face] σ : ℂ)) :
    ∃ z : space Q, ‖y - J₀ z‖ ≤ A*Z*(2/b/u)^q := by
  exact estimate_of_system c hν hS ha hl hn hu hW ht he d hN hp
    (equip c hν hS ha hl hn hu hW ht he d hN hm h htest)
    hheat hg hq hb hmb hr X hz hx hfar hk v y hy hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end

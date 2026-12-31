module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Dilation

/-! The magnetic annulus gives a scalar flux and its one-step value reproduces the change of unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff)
open UniqueCFT.Rigidity.Ward (annulus radial_rate flow pairAt WardLaw Flux twist_apply flow_cancel logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {χ : Vector → ℝ} {ρ α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {J : ℝ → Jet ℂ n}

local notation "Y" => labels p w (label V f)
local notation "φ" => lower a M ψ
local notation "D" => generator w t φ

theorem exists_shell (hu : Moves a M w ψ u) (hp : Prepared a V f t α)
    {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hf : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g)
    (hχ : Cutoff χ ρ) {δ : Jet ℂ n} (hδ : Axis.Slope V f w ψ u χ δ) :
    ∃ J, ShellValue p V f w ψ u χ J ∧
      ∀ d, scalarAction (J (logRadius b⁻¹ d)) = scalarAction (motion ψ t δ d - δ) := by
  choose J hJ using fun s => shell_scalar p hu hp hχ hδ hν hS hf hQ s
  refine ⟨J,hJ,fun d => ?_⟩
  obtain ⟨i,hi⟩ := Short.Spin.vector_unit a M V f hp.full (hp.lower.trans hp.upper) 0
  have h₁ : IsUnit (Pair.jetRead a M φ (V.entry a M i ((label V f 0).input 0))) := by
    have h₂ := congrFun (Short.Spin.column_label a M V f 0) i
    change V.entry a M i ((label V f 0).input 0) = Short.Spin.vector a M V f 0 i at h₂
    rw [h₂]
    exact hi.map _
  exact congrArg scalarAction (h₁.mul_right_cancel
    ((hJ _ V i 0).symm.trans (shell_power p hu hp hχ hδ V i 0 d)))

theorem shell_derivative (hp : Prepared a V f t α) (hχ : Cutoff χ ρ)
    (hJ : ShellValue p V f w ψ u χ J) : ∃ d, HasDerivAt J d 0 := by
  obtain ⟨i,hi⟩ := Short.Spin.vector_unit a M V f hp.full (hp.lower.trans hp.upper) 0
  let X := Pair.jetRead a M φ (V.entry a M i ((label V f 0).input 0))
  have h₁ : IsUnit X := by
    have h₂ := congrFun (Short.Spin.column_label a M V f 0) i
    change V.entry a M i ((label V f 0).input 0) = Short.Spin.vector a M V f 0 i at h₂
    dsimp only [X]
    rw [h₂]
    exact hi.map _
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp h₁
  let L : Jet ℂ n →L[ℝ] Jet ℂ n := LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ y)
  have hcont := legJet_continuous (u := u) (ψ := ψ) (w := w) p hp.available V i (label V f 0)
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (radial_rate hχ hcont 0).2
  refine ⟨_,hd.congr_of_eventuallyEq (.of_forall fun x => ?_)⟩
  rw [Function.comp_apply,hJ x V i 0]
  change J x = J x * X * y
  rw [mul_assoc,hy,mul_one]

theorem spin_flux (hu : Moves a M w ψ u) (hp : Prepared a V f t α)
    (hχ : Cutoff χ ρ) (hJ : ShellValue p V f w ψ u χ J)
    (hk : WardLaw D (extra a M Y φ 2)) (hk₂ : WardLaw D (mixed a M Y φ 2))
    {x : Vector} (hx : x ≠ 0) (y : Fin 2 → Jet ℂ n) (c : (Fin r ⊕ Fin 2) → Jet ℂ n)
    (hunit : IsUnit (mixed a M Y φ 2 (pairAt x) ![spin r n y,c])) :
    ∃ S₁, Flux (spinRate φ t) (fun s => scalarAction (J s)) S₁ := by
  obtain ⟨d,hd⟩ := shell_derivative p hp hχ hJ
  refine ⟨scalarAction d,fun s₀ τ z => ?_,fun z => ?_⟩
  · have hc : scalarAction (J τ) (flow (spinRate φ t) s₀ z) =
        flow (spinRate φ t) s₀ (scalarAction (J τ) z) := by
      rw [Axis.spin_flow φ t hp.base,Axis.spin_flow φ t hp.base,map_smul]
      refine congrArg (_ • ·) (funext fun i => ?_)
      rw [scalar_apply,Pi.smul_apply,Pi.smul_apply,scalar_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
    rw [twist_apply,hc,flow_cancel,shell_add p hu hp hχ hJ hk hk₂ hx y c hunit]
    funext i
    rw [scalar_apply,Pi.add_apply,scalar_apply,scalar_apply,add_mul]
  let L : Jet ℂ n →L[ℝ] (Fin 2 → Jet ℂ n) :=
    ContinuousLinearMap.pi fun i => LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ (z i))
  exact L.hasFDerivAt.comp_hasDerivAt 0 hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end

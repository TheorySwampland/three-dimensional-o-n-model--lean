module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identify the homogeneous principal on every ray by extracting the resonant coefficient from the dilated triple, then cancelling the unit magnetic pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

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
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Smooth (neutral outputKernel)
open Band (EnergyIndex)
variable (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (hp : Prepared a V f t α)


variable {ψ u} {θ : Vector → Jet ℂ n} (hθ : Principal (V := V) (f := f) p w ψ u θ)
open UniqueCFT.Rigidity.Ward (Expands flow pair_dilation triple_dilation)
local notation "φ" => lower a M ψ
local notation "D" => generator w t φ

include hθ hp in
set_option maxHeartbeats 1400000 in
theorem principal_scale (hu : Moves a M w ψ u)
    (hk : WardLaw D (extra a M Y φ 2)) (hk₂ : WardLaw D (mixed a M Y φ 2))
    {x₀ : Vector} (hx₀ : x₀ ≠ 0) (y : Fin 2 → Jet ℂ n) (c : (Fin r ⊕ Fin 2) → Jet ℂ n)
    (hunit : IsUnit (mixed a M Y φ 2 (pairAt x₀) ![spin r n y,c])) (s₀ : ℝ)
    {z : Vector} (hz : z ≠ 0) : Real.exp (3*s₀) • θ (Real.exp s₀ • z) = θ z := by
  let x := Real.exp (-s₀) • x₀
  have hx : x ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hx₀
  let x' := Real.exp s₀ • x
  have hx' := smul_ne_zero (Real.exp_pos s₀).ne' hx
  let y' := flow (spinRate φ t) s₀ y
  let c' := flow D s₀ c
  have hf : flow D s₀ (spin r n y) = spin r n y' := (spin_flow _ _ _ _).symm
  obtain ⟨T₁,h₁⟩ := triple_series (a := a) (M := M) (w := w) (ψ := ψ) (u := u) p V f hp.available x' hx' y c
  obtain ⟨T₂,h₂⟩ := triple_series (a := a) (M := M) (w := w) (ψ := ψ) (u := u) p V f hp.available x hx y' c'
  let T := max 3 (max T₁ T₂)
  obtain ⟨L⟩ := hp.available.2 T (le_max_left _ _)
  let C₀ := channels p hu hp L
  have hv : D (pad r n u) = 0 := by
    rw [generator,both_pad,velocity_rate hu,map_zero]

  have h₃ : Real.exp (9*s₀) •
      readBand ψ Y L ![spin r n y,c] 0 Δ y (Axis.resonance v T) (pairAt x')
        (Axis.table p w ψ u V f L Δ (Real.exp s₀ • z)) =
      readBand ψ Y L ![spin r n y',c'] 0 Δ y' (Axis.resonance v T) (pairAt x)
        (Axis.table p w ψ u V f L Δ z) := by
    have ha := h₁ _ ((le_max_left _ _).trans (le_max_right _ _)) L
    have hb := h₂ _ ((le_max_right _ _).trans (le_max_right _ _)) L
    refine C₀.extract (smul_ne_zero (Real.exp_pos _).ne' hz) hz
      (Expands.smul (L := fun e => readBand ψ Y L ![spin r n y,c] 0 Δ y e (pairAt x')) ha (Real.exp (9*s₀))) hb ?_
    have ht : Tendsto (fun N : ℕ => C₀.r^N • z) atTop (𝓝 0) := by
      simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one C₀.ratio.1.le C₀.ratio.2).smul_const z
    filter_upwards [ht.eventually (eventually_ne_nhds hx.symm)] with N hN
    rw [smul_comm (C₀.r^N) (Real.exp s₀)]
    have hd := triple_dilation hk (fun _ hy => extra_joint Y φ hp.available hy)
      hv hx (smul_ne_zero (pow_ne_zero _ C₀.ratio.1.ne') hz) hN (spin r n y) c s₀
    rw [hf] at hd
    exact hd
  rw [value_at p w hp hθ L (pair_region hx') _ 0 y rfl
      (smul_ne_zero (Real.exp_pos _).ne' hz),
    value_at p w hp hθ L (pair_region hx) _ 0 y' rfl hz] at h₃
  have hpair := pair_dilation hk₂ (fun _ hy => joint_at a M Y φ hp.available
    (region_separated (q := 2) ▸ hy)) hx (spin r n y) c s₀
  rw [hf] at hpair
  have xx : x' = x₀ := by
    unfold x' x
    rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  rw [← xx] at hunit
  apply hunit.mul_right_cancel
  have h₄ := congrArg (fun z : Jet ℂ n => Real.exp (-6*s₀) • z) h₃
  change Real.exp (-6*s₀) • (Real.exp (9*s₀) • _) = Real.exp (-6*s₀) • _ at h₄
  rw [smul_smul,← Real.exp_add,show -6*s₀ + 9*s₀ = 3*s₀ by ring,← smul_mul_assoc] at h₄
  refine h₄.trans ?_
  conv_rhs => rw [hpair]
  exact (mul_smul_comm _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end

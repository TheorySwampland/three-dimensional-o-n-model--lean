module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from the lattice centering constant to the vacuum
coefficient costs a vanishing error against every unit test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Critical Stress Stress.Fixed NonGaussian
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit Measured)
open Selection.Network.Height
open Selection.Network.Height.Window (readings)
open Selection.Network.Eliminate (low sampleMesh sampleMesh_val)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber)
open Recovery.Plane (Realization pairing)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recursion.Hop (spot cell)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ a : ℝ} {S : LatticeFamily}
    {R c : Spacing} {p : RealTest} {i : ℕ → ℕ} {m : ℕ} {I : Type} [Fintype I]
    {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {Y : ℕ → Ω → ℝ} {Z : Field 2 → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ)
    (hi : Tendsto i atTop atTop) (hi₀ : ∀ n, 0 < i n)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (sampleMesh unit (width m*i n))) atTop (𝓝 Q))
    (q : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun n => field S (axialUnit hν) (sampleMesh unit (width m*i n))))
    (hb : ∀ n, IsBoundedObservable (Y n)) (hZ : Measurable Z)
    (h : Square ρ (fun n => Y n ∘ π n) (Z ∘ G))


private theorem centered_eq {l : ℕ} (hl : 0 < l) (hc : c.val ≤ R.val)
    (e : OrthonormalBasis I ℝ (low Q Δ a)) (F : I → readings (chamber 0 c))
    (j : I) (σ : Ω) :
    let A := Window.inside (V := chamber 0 c) hS (axialUnit hν) (sampleMesh R l) l
    rawAt hν hS R e F l (Pi.single j 1) σ =
      (A (centered s hc (F j))).val σ -
        ((∫ τ, (A (symmetric (F j))).val τ ∂ν.toMeasure) - centerValue s hc (F j)) := by
  intro A
  have hr : c.val ≤ (sampleMesh R l).val*l := by
    rwa [sampleMesh_val R hl,div_mul_cancel₀ _ (Nat.cast_pos.mpr hl).ne']
  rw [rawAt_single,← symmetric_inside hν hS hc hl,center]
  dsimp only [A]
  simp_rw [Window.inside_val hS _ hr,Function.comp_apply,centered_val]
  ring

private theorem error {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b))
    (hY : ∀ n σ, |Y n σ| ≤ 1) :
    Tendsto (fun n => ∫ σ, (a n-b)*Y n σ ∂ν.toMeasure) atTop (𝓝 0) := by
  have ht := ((ha.sub_const b).norm)
  rw [sub_self,norm_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [integral_const_mul,norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (integrable_const (1:ℝ)) (.of_forall (hY n))).trans_eq ?_)
  rw [integral_const,probReal_univ,one_smul]

include hp hw hQ hi hi₀ hl q hb hZ h

theorem raw_pair (hY : ∀ n σ, |Y n σ| ≤ 1) (hZb : ∀ ω, |Z ω| ≤ 1)
    (hj : Joint Q) (hc : c.val ≤ R.val) (hm : 8 ≤ width m) (hR : R.val < 1/4096)
    (hA : Tendsto (fun n => law ν S (axialUnit hν) (sampleMesh R (i n))) atTop (𝓝 (normalizedLaw Q)))
    (e : OrthonormalBasis I ℝ (low Q Δ a)) (F : I → readings (chamber 0 c)) (j : I) :
    Tendsto (fun n => ∫ σ, spread (grid (i n) m) (rawAt hν hS R e F (i n) (Pi.single j 1)) σ *
      Y n σ ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, (block s hc hm (centered s hc (F j))).val ω * Z ω ∂(normalizedLaw Q).toMeasure)) := by
  let b (n) := (∫ τ, (Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) (symmetric (F j))).val τ ∂ν.toMeasure) - centerValue s hc (F j)
  have ht := block_pair hν hS hp hw hQ s hi hi₀ hl q hb hZ h hZb hc hm (centered s hc (F j))
  have h₁ := (tracks_inner s hν hS hi hc (symmetric (F j))).integral hS hj hi hR hA
  have h₂ := ht.sub (error (ν := ν) h₁ hY)
  rw [sub_zero] at h₂
  refine h₂.congr fun n => ?_
  let X := (Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) (centered s hc (F j))).val
  have hx : IsBoundedObservable X :=
    (Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) (centered s hc (F j))).property.1
  have hh (σ : Ω) :
      spread (grid (i n) m) (rawAt hν hS R e F (i n) (Pi.single j 1)) σ =
        spread (grid (i n) m) X σ - b n := by
    have hc₁ : 0 < ((box m).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr
      ⟨0,Construction.WallGate.origin_mem _⟩)
    have he (τ) : rawAt hν hS R e F (i n) (Pi.single j 1) τ = X τ - b n :=
      centered_eq hν hS s (hi₀ n) hc e F j τ
    rw [spread_grid (hi₀ n),spread_grid (hi₀ n),gather,gather]
    simp_rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ hc₁.ne']
  change (∫ τ, spread (grid (i n) m) X τ * Y n τ ∂ν.toMeasure) -
    (∫ τ, b n * Y n τ ∂ν.toMeasure) = _
  simp_rw [hh,sub_mul]
  exact (integral_sub (((spread_bounded (grid (i n) m) hx).mul (hb n)).integrable ν)
    (((hb n).smul (b n)).integrable ν)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Controlled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Reflect
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed
open Stress.Fixed.Gap.Report (average average_bounded window)
open Equator.Rigid (axialUnit)
open Current.Lattice.Layer (bounded_memLp)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m : ℕ} {B M R : ℝ} {r s : ℕ → ℕ}
    {u v : ℕ → Fin m → Site → SpinSpace 2} {noise : ProbabilityMeasure ℝ}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Q : FieldLaw 2}

private theorem cost_shift {Y Z : Observable} (ν : ProbabilityMeasure Ω)
    (hy : IsBoundedObservable Y) (hz : IsBoundedObservable Z) :
    Cube.l2 ν.toMeasure Z - Cube.l2 ν.toMeasure Y ≤ Cube.l2 ν.toMeasure (Y-Z) := by
  have hu := bounded_memLp hy ν
  have hv := bounded_memLp hz ν
  rw [Cube.l2_eq_norm hu,Cube.l2_eq_norm hv,Cube.l2_eq_norm (hu.sub hv),
    MemLp.toLp_sub,norm_sub_rev]
  exact norm_sub_norm_le _ _

theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto r atTop atTop) (X : ∀ i, Wall.Test (r i))
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j x, x ∈ window 256 (s i) →
      ‖u i j x - v i j x‖ ≤ ε * ((a i).val ^ 3 * (axialUnit hν (a i)).val))
    (hw : ∀ᶠ i in atTop, ∀ x ∈ window 256 (s i),
      x ∉ box (8 * r i) ∧ ‖position (a i) x‖ ≤ R)
    (hn : noise.toMeasure ≪ volume) (hB : 0 ≤ B)
    (h : Controlled ν (fun i => (X i).val) s noise v B) :
    Controlled ν (fun i => (X i).val) s noise u B := by
  intro ε hε
  let δ := ε/(B+2)
  have hb := add_pos_of_nonneg_of_pos hB (show (0 : ℝ) < 2 from zero_lt_two)
  have hd : 0 < δ := div_pos hε hb
  have he : (B+2) * δ = ε := mul_div_cancel₀ _ hb.ne'
  have hh := approximate hν hS hp ha hl hr X hx s u v hclose hw noise hn hd
  filter_upwards [hh,h δ hd] with i h₁ h₂ w hwt
  let F := average 256 (s i) noise (u i) w
  let H := average 256 (s i) noise (v i) w
  have hf : IsBoundedObservable F := average_bounded _ _ _ _ hwt
  have hg : IsBoundedObservable H := average_bounded _ _ _ _ hwt
  have hsub : Gap.pairing ν (X i).val F - Gap.pairing ν (X i).val H =
      ∫ σ, (X i).val σ * (F-H) σ ∂ν.toMeasure := by
    rw [Gap.pairing,Gap.pairing,← integral_sub
      (((X i).property.1.mul hf).integrable ν) (((X i).property.1.mul hg).integrable ν)]
    exact integral_congr_ae (.of_forall fun σ => (mul_sub ..).symm)
  obtain ⟨hp',hq⟩ := h₁ w hwt
  rw [← hsub] at hp'
  have hc := mul_le_mul_of_nonneg_left ((cost_shift ν hf hg).trans hq) hB
  have hi := (abs_sub_abs_le_abs_sub ..).trans hp'
  have hj : |Gap.pairing ν (X i).val H| ≤ B * Cube.l2 ν.toMeasure H + δ := h₂ w hwt
  change |Gap.pairing ν (X i).val F| ≤ B * Cube.l2 ν.toMeasure F + ε
  linarith only [he,hc,hi,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
end

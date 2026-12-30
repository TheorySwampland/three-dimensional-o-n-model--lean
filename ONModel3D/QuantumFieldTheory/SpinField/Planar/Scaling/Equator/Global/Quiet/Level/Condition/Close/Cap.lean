module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a shrinking disk the spherical preparation can be replaced by
a preparation supported near that disk. Its cost is measured at the
strength of the source after rescaling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Critical Critical.Interaction Filter MeasureTheory Metric
open Equator.Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open NonGaussian (betaChi)
open Selection.Speed (spacing)
open UniqueCFT.Modular.Inclusion (Ground)
open Strong (NearCaps capField capField_upper capField_near capField_floor)
open scoped Topology

theorem Uniform.caps {Q : FieldLaw 2} {Δ c : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {G : Ground H} {J : space Q →ₗᵢ[ℂ] H} (h : Uniform hu G J) (hd : Δ ∈ Set.Ioo (0:ℝ) 1) :
    NearCaps hu G J := by
  intro τ hτ k
  have hm := tendsto_rpow_atTop (one_div_pos.mpr (show 0 < 3-Δ by linarith only [hd.2]))
  have hg := h zero_lt_one (show (0:ℝ) < 1/5000 by norm_num) zero_lt_one
    (show (1+τ)/2 < 1 by linarith only [hτ]) (k+1)
  filter_upwards [eventually_gt_atTop 0,hg,
    hm.eventually (Mesh.shrink hτ (show (1:ℝ) ≤ 2 by norm_num) k)] with T hT hh h'
  intro m r hr hr' X Y hx hy hX hY
  obtain ⟨hM,hr₀,hr₁,hk⟩ := h' r hr
  have hL : Along (ball 0 r) (r/2) (1/5000*T)
      (fun x => T * Sphere.weight (3-Δ) x) (capField Δ T r) := by
    intro z hz x _ hx'
    rw [mem_ball,dist_zero_right] at hz
    have hh : ‖x‖ ≤ 3*r := by
      linarith only [hz,norm_sub_norm_le x (base z),base_le z,hx']
    have hl := capField_floor hd hr₀ hr' hT.le hh
    rw [capField_near hr₀ hh] at hl ⊢
    exact ⟨rfl,by linarith only [hl]⟩
  have hR : ∀ z ∈ ball (0:ℂ) r, ‖z‖ ≤ 1 := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    exact hz.le.trans hr'
  have h₁ := Upper.spherical (3-Δ) hT.le
  have h₂ := capField_upper hT.le Δ r
  simp only [one_mul] at hh
  have he := hh (r/2) hr₁ (by linarith only [hr']) isOpen_ball hR h₁ h₂ hL hx hy hX hY
  intro a ha hN
  have hp : 0 ≤ 1/(m*(r/2))^(k+1) := by positivity
  exact (he a ha hN).trans ((le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 2)).trans hk)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem near_caps (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {Δ : ℝ} (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) :
    NearCaps (Sphere.calibrate hν hS hp hQ hd).2.1 P₀ j₀ :=
  Uniform.caps (physical r hν hS ha hl hn hu hv ht he hp hQ hd hc)
    (prepare_dimension hν hS hp hQ hd)

theorem caps (hp : p ≠ 0) : OnSource hν hS hp Q Strong.Caps := by
  intro hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  have hC := Corner.circles hν hS hp hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  exact Strong.caps_grid r hν hS ha hl hn hu hW ht he hp hQ hd hc K hD hY hC
    (near_caps r hν hS ha hl hn hu hW ht he hp hQ hd hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end

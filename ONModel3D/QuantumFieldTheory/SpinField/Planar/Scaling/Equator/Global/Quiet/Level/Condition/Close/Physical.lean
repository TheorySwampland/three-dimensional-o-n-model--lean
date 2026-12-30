module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Surface
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rapid local agreement of two physical preparations. The density
bounds away from the patch are used only for the upper envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Equator.Loop.Time Rigid.Special.Axis
open Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization future space)
open Planar.Recovery.Plane.Embedding (j)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

def Uniform {Q : FieldLaw 2} {Δ c : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (G : Ground H) (J : space Q →ₗᵢ[ℂ] H) : Prop :=
  ∀ {R α C τ : ℝ}, 0 < R → 0 < α → 0 < C → τ < 1 → ∀ k : ℕ, ∀ᶠ T : ℝ in atTop,
    let M := T^(1/(3-Δ))
    ∀ b : ℝ, M^(-τ) ≤ b → b ≤ 1 →
    ∀ {D : Set ℂ}, IsOpen D → (∀ z ∈ D, ‖z‖ ≤ R) →
    ∀ {F G' : Point 2 → ℝ}, Upper (3-Δ) (C*T) F → Upper (3-Δ) (C*T) G' →
      Along D b (α*T) F G' →
    ∀ {X Y : Lp ℝ 2 Q.toMeasure},
    ∀ (hx : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure)
      (hy : MemLp (fun w => Real.exp (Y w)) 2 Q.toMeasure),
    DensityReads hu (future.indicator F) X → DensityReads hu (future.indicator G') Y →
    Read.Align.Close (planeNet G.net D) (J (fieldSource hx)) (J (fieldSource hy)) (1/(M*b)^k)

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

theorem physical (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {Δ : ℝ} (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) :
    Uniform (Sphere.calibrate hν hS hp hQ hd).2.1 P₀ j₀ := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hq := hg.unit hν hS hp hQ
  have hh := Sphere.calibrate hν hS hp hQ hd
  have hΔ := prepare_dimension hν hS hp hQ hd
  have hδ : Δ < 3 := by linarith only [hΔ.2]
  have hE (i) : (a i).val = Real.exp (-t i) := (he i).trans (Real.exp_neg _).symm
  have hg' := Trace.actual_grid hν hS ha hl hn hu hv ht he
  intro R α C τ hR hα hC hτ k
  have hm := comparison hν hS hp ha hl hd hc (Rigid.normalized_limit hν hS hp ha hl hq)
    hh.2.1 hh.1 hτ hR hα hC.le k
  have hM := tendsto_rpow_atTop (one_div_pos.mpr (sub_pos.mpr hδ))
  filter_upwards [eventually_gt_atTop 0,hM.eventually hm] with T hT h
  intro M b hb hb' D hd' hD F G' hF hG hA X Y hx hy hX hY
  have h₀ : 0 < C*T := mul_pos hC hT
  obtain ⟨v,hv',hf⟩ := source_limit r hν hS ha hl hn hu (nested_le U hv) ht he hp hQ hd hΔ
    hq h₀ hF hx hX
  obtain ⟨w,hw',hg''⟩ := source_limit r hν hS ha hl hn hu (nested_le U hv) ht he hp hQ hd hΔ
    hq h₀ hG hy hY
  have heq : (T^(1/(3-Δ)))^(3-Δ) = T := by
    rw [← Real.rpow_mul hT.le,one_div,inv_mul_cancel₀ (sub_pos.mpr hδ).ne',Real.rpow_one]
  have hh' := h b hb hb'
  rw [heq] at hh'
  have hplane : planeNet (P₀).net D = Light.Plane.localNet hν (nested_le U hv) (ht.mono_left hu) D :=
    hg'.plane hd'
  rw [hplane]
  exact plane hu (nested_le U hv) hE hh' hδ h₀.le hD hF hG hA
    (Strong.local_zone hg'.exterior hd') hv' hw' hf hg''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Scale.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Dilation.Decay
import Mathlib.Tactic.Ring

/-! Contract the jump against the unit dilation. Its spatial term
is the negative derivative of the physical dilation group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Dilation

open Radial Radial.Trace MeasureTheory
open scoped InnerProductSpace

theorem weight_id (s : ℝ) (f : Fin 3 → ℂ → ℂ) (z : ℂ) :
    Radial.Trace.weight id s f z = s • f 0 z + Complex.I * (z.re • f 1 z + z.im • f 2 z) := by
  simp [Radial.Trace.weight,Fin.sum_univ_three,Cylinder.point,Axis.Purity.Insert.Rotation.π,
    Equiv.swap_apply_def,← Complex.coe_smul,smul_eq_mul]
  ring

theorem integral_id {q : ℝ} (hq : 0 < q) {f : Fin 3 → ℂ → ℂ} (hf : ∀ k, Continuous (f k))
    (s : ℝ) :
    (∫ z, plateAt q z • Radial.Trace.weight id s f z) =
      s • (∫ z, plateAt q z • f 0 z) +
      Complex.I * (∫ z : ℂ, plateAt q z • (z.re • f 1 z + z.im • f 2 z)) := by
  have h₀ : Integrable (fun z => plateAt q z • f 0 z) :=
    ((plateAt_smooth q).continuous.smul (hf 0)).integrable_of_hasCompactSupport
      (plateAt_compact hq).smul_right
  have h₂ : Integrable (fun z : ℂ => plateAt q z • (z.re • f 1 z + z.im • f 2 z)) :=
    ((plateAt_smooth q).continuous.smul ((Complex.continuous_re.smul (hf 1)).add
      (Complex.continuous_im.smul (hf 2)))).integrable_of_hasCompactSupport
        (plateAt_compact hq).smul_right
  have ha : Integrable (fun z => s • plateAt q z • f 0 z) := h₀.smul s
  rw [← integral_smul,← integral_const_mul,← integral_add ha (h₂.const_mul Complex.I)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [weight_id,← Complex.coe_smul,smul_eq_mul]
  ring

open Critical MeasureTheory Filter NonGaussian
open Axis.Purity.Insert (Grid Column)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Thermal.Dose.Transport.Physical (inverse inversion scaling)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends
local notation "V" => inverse (inversion d.speed) Θ (scaling d.speed) 0
local notation "R" => travel (translation hν hW g.tends)


open Critical.Interaction
open Axis.Purity.Insert (germ)
open WallFilter.Plane (Annular opposite)

variable {g} (hc : Conformal (Equator.Magnetic.kernel g.Q) X.Δ)

local notation "G₀" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn
  g.large hW g.speed g.scale
local notation "L₀" => scaling d.speed
local notation "U₀" => time R

include hc

set_option maxHeartbeats 1600000 in
theorem weight_dilation {r b q : ℝ} {A : H →L[ℂ] H}
    (hr : 0 < r) (hb : 0 < b) (hq : 2*r ≤ q) (hA : Annular G₀ U₀ V L₀ r b A)
    {y : H} (hy : y ∈ orbit U₀) (s : ℝ) :
    (∫ z : ℂ, plateAt q z • Radial.Trace.weight id s (Radial.Trace.jump (germ hW X) y A Ω) z) =
      ⟪y,s • energy U₀ (A Ω) - deriv (fun t => L₀ t (A Ω)) 0⟫_ℂ := by
  have h := (Inversion.identity c hn hW d X hc).region
  have hΩ : Ω ∈ orbit U₀ := fixed_orbit h.fixed
  have hj (k) : Continuous (Radial.Trace.jump (germ hW X) y A Ω k) :=
    (continuous_current (germ hW X) (travel_shift _) (plane_commute hν hW g.tends)
      (plane_clock hν hW g.tends) (plane_symm hν hW g.tends) hy hΩ (hA.direct h) k).comp
      (continuous_const.prodMk continuous_id)
  have ht := weight_time c hn hW d X hc hr hb hq hA hy s
  simp only [weight_axis] at ht
  rw [integral_id (by linarith only [hr,hq] : 0 < q) hj s, ht,
    scale_plate c hn hW d X hc hr hb hq hA hy, inner_sub_right]
  simp only [← Complex.coe_smul, inner_smul_right, smul_eq_mul, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul, sub_eq_add_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Dilation
end

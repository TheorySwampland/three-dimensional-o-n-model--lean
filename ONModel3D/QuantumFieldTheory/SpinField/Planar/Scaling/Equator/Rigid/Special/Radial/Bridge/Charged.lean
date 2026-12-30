module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cluster.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the outer charge as a right derivative of the conjugate
heat. It suffices to test vectors with two positive heat lengths
behind the fixed plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius.Table (place)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace


open Thermal.Exclusion.Delete.Exterior.Shell renaming velocity → shellVelocity
open Flux (charge enlarge)

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Experiment u P H) {a D : ℝ}

def GeneratorLaw (R D : ℝ) : Prop :=
  ∀ b > (0:ℝ), ∀ c > (0:ℝ), ∀ y w : H,
    let x := E.p (R/2) (E.p b (E.J.push (E.p c) y))
    HasDerivWithinAt (fun r => E.J.push (E.p r) (E.p R x)) (-(E.p R w)) (Set.Ici 0) 0 →
    charge (E.response R (Fin.elim0 : Fin 0 → Mark) 0 x) (shellVelocity 1) (enlarge D) +
      E.mixed R (Fin.elim0 : Fin 0 → Mark) 0 w = 0

private theorem scale_charge (T : Point 2 → Planar.Stress.Tensor) (a D : ℝ) :
    charge T (shellVelocity a) (enlarge D) = a⁻¹ * charge T (shellVelocity 1) (enlarge D) := by
  unfold charge
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Flux.density,shellVelocity,inv_one,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem balance_wave {x w : H} {t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : E.GeneratorLaw (a/4) D) (hw : HasDerivAt (Contour.wave E.J E.l E.p a x) w t) :
    E.Balance a D (Fin.elim0 : Fin 0 → Mark) 0 (Contour.wave E.J E.l E.p a x t) w := by
  have hm := Contour.wave_generator E.heats ha ht hw
  obtain ⟨b,hb,c,hc,y,he⟩ := Contour.wave_prepared E.heats ha ht x
  rw [he,neg_smul] at hm
  have h₁ := h b hb c hc y (a • w) (by
    rw [ContinuousLinearMap.map_smul_of_tower]
    exact hm)
  rw [map_smul,smul_eq_mul] at h₁
  rw [Balance,he,scale_charge]
  have h₂ := congrArg (a⁻¹ * ·) h₁
  rwa [mul_add,inv_mul_cancel_left₀ ha.ne',mul_zero] at h₂

end Experiment

open Axis.Purity.Insert (Grid Column)
open Axis.Purity (frame)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Detection
open UniqueCFT.Entropy.Pressure (heat)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    {N r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Observable}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))

local notation "H₀" => Hilbert hν (nested_le u hW) g.tends
local notation "P₀" => fiber d.heated I hI
local notation "C₀" => frame hν hW g.tends (realizes hν g.large hW g.speed d.heated I hI)


open Recovery.Plane.Cone.Physical (translation)

local notation "T₀" => translation hν hW g.tends
local notation "U₀" => Radial.time (travel T₀)

theorem physical_clock : Clock U₀ (heat d.space.clock) := by
  refine Radial.clock d.space.clock_continues (travel_shift T₀).time_group fun s v => ?_
  change (T₀).op (s • Axis.Dilation.unit + UniqueCFT.Geometry.Pulse.plane 0) v =
    (T₀).op (s • Axis.Dilation.unit) v
  rw [show UniqueCFT.Geometry.Pulse.plane 0 = 0 by simp [UniqueCFT.Geometry.Pulse.plane],add_zero]

theorem charged_of_generator (K : Column g)
    (h : ∀ {r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Observable}
      (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
      (hA : 0 < A) (hx : Mixing.Priced ↑u r X A) (D R : ℝ), 32*b < D → 2^14*D < R →
      (physical g c hn hW d I hI hN K hb hr hA hx).GeneratorLaw R D) :
    Charged g c hn hW d I hI hN K := by
  intro a D hD ha t ht x
  have ha₀ : 0 < a := by linarith only [hD,ha]
  have hv := (Contour.wave_differentiable d.stage.heats
    (physical_clock g c hn hW d) ha₀ ht x).hasDerivAt
  refine ⟨_,hv,?_⟩
  intro r b A X hb hr hA hx hd
  exact Experiment.balance_wave _ ha₀ ht (h hb hr hA hx _ _ hd ha) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end

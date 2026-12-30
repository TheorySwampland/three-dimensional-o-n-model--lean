module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Basic
import Mathlib.Tactic.Positivity

/-! A normalized trace has both endpoint actions and angular
measurability after any bounded Lipschitz change of the reading. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Recovery.Plane (space Realization)
open Recovery.Plane.Embedding (j)
open Equator.Loop.Time
open Light.Plane (nested_le)
open UniqueCFT.Modular.Inclusion (Kinematics)
open scoped Topology

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {J : space Q →ₗᵢ[ℂ] H}
    {X Y : Field 2 → ℝ} {c : ℝ}

theorem TraceAction.congr (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (h : TraceAction M J c X) (he : X =ᵐ[Q.toMeasure] Y) (hm : Measurable Y)
    (hb : ∀ w, |Y w| ≤ c) : TraceAction M J c Y where
  measurable := hm
  bound := hb
  inside a b ha hb hab :=
    (h.inside a b ha hb hab).congr ((ht a).quasiMeasurePreserving.ae_eq_comp he)
  lower := h.lower.congr he
  upper := h.upper.congr ((ht _).quasiMeasurePreserving.ae_eq_comp he)

/-- Bounded Lipschitz functions of a ray reading give physical trace actions. -/
def RayAction (M : VonNeumannAlgebra H) (J : space Q →ₗᵢ[ℂ] H) (Y : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∀ {f : ℝ → ℝ} {k b : ℝ}, Continuous f → 0 < k → 0 < b →
    (∀ y x, |f y - f x| ≤ k * |y - x|) → (∀ x, |f x| ≤ b) → TraceAction M J b (f ∘ Y)

end

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "htU" => ht.mono_left hu
local notation "P₀" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem RayReading.action (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M} {ψ : Plane → ℝ} {Y : Lp ℝ 2 Q.toMeasure}
    {c : ℝ} (w : RayReading hm c ψ Y) (hs : ∀ q ∈ tsupport ψ, 0 < q 1) :
    RayAction ((P₀).net.cut 0) j₀ Y := by
  obtain ⟨X,hX,hY⟩ := w
  intro f k b hf hk hb hlip hbd
  let g := fun x => f (c*x)
  have hg : Continuous g := hf.comp (continuous_const.mul continuous_id)
  have hgl (y x : ℝ) : |g y - g x| ≤ k * (|c|+1) * |y - x| := by
    refine (hlip (c*y) (c*x)).trans ?_
    rw [← mul_sub,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) hk.le) (abs_nonneg _)
  have h := trace_action r hν hS ha hl hn hu hv ht he hp hQ K hX hs
    hg (by positivity : 0 < k * (|c|+1)) hb hgl (fun _ => hbd _)
  exact h.congr (tilt_preserving hν hS hp hQ) (hY.symm.fun_comp f)
    (hf.measurable.comp (Lp.stronglyMeasurable Y).measurable) fun _ => hbd _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

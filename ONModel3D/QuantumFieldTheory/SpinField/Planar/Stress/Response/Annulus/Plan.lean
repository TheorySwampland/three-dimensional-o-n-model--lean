module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Regime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Regime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Total

/-! Design scales and the common compact region for the tests. The clipping parameter and the physical pitch are selected before the spin lattice is sent to its limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open NonGaussian Mesh
open Mesh.Root (Nets)
open Height.Distance (Profile)
open scoped Classical



section
variable {ν : Grid.Law} {W : Grid.Window} {k : ℕ} {D A β P : ℝ}
    {u : Test} {l : Filter (ℝ × ℕ)}

/-- One radius controls the stress centers, both marked windows and the stream. -/
theorem radius_exists (R : Local.Region u) :
    ∃ d : ℝ, 0 < d ∧ (∀ p ∈ R.carrier, ‖p‖ ≤ d) ∧
      (∀ p ∈ Support.active u, ‖p‖ ≤ d) ∧
      (∀ x ∈ tsupport ⇑u.left, ‖x‖ ≤ d) ∧ (∀ y ∈ tsupport ⇑u.right, ‖y‖ ≤ d) := by
  have hc := ((R.apart.compact.union (Support.compact_active u)).union
    u.compact_left.isCompact).union u.compact_right.isCompact
  obtain ⟨d,hd,hb⟩ := hc.isBounded.exists_pos_norm_le
  exact ⟨d, hd, fun p hp => hb p (Or.inl (Or.inl (Or.inl hp))),
    fun p hp => hb p (Or.inl (Or.inl (Or.inr hp))),
    fun p hp => hb p (Or.inl (Or.inr hp)), fun p hp => hb p (Or.inr hp)⟩

theorem cutoff (hA : 0 < A) :
    Tendsto (Mesh.depth A) (𝓝[>] (0:ℝ)) atTop :=
  (tendsto_rpow_atTop hA).comp (tendsto_atTop_add_const_left _ 1 Coarse.log_tends)

def charge (P β M : ℝ) := P * M ^ (3:ℝ) * Real.exp (-(β*M))

theorem charge_pos (hP : 0 < P) {M : ℝ} (hM : 1 ≤ M) (β : ℝ) :
    0 < charge P β M := by
  unfold charge
  positivity

theorem supply (s : Root.Regime l) (hk : 4 ≤ (k:ℝ)) (hA : 0 < A)
    (hu : Mesh.Root.Block.Uniform ν W k D β P) :
    ∀ᶠ t in l, 524288 ≤ depth A t.1 ∧ ∃ N : Nets,
      N.k = k ∧ N.D = D ∧ N.length false = (t.2:ℝ) * t.1 ∧ N.Comparable ∧
        Estimate N false ν W (depth A t.1) (charge P β (depth A t.1)) := by
  obtain ⟨ℓ₀,M₀,hu⟩ := hu
  have hd := (cutoff hA).comp s.physical
  filter_upwards [s.spread.eventually_ge_atTop (4*(k:ℝ)), s.spread.eventually_ge_atTop ℓ₀,
    hd.eventually_ge_atTop 524288, hd.eventually_ge_atTop M₀] with t h₁ h₂ h₃ h₄
  change 524288 ≤ depth A t.1 at h₃
  let N := Root.design k D A t.1 t.2 hk h₁ (by linarith)
  refine ⟨h₃, N, rfl, rfl, rfl, ?_, ?_⟩
  · intro b c
    change (t.2:ℝ)*t.1 ≤ 2*((t.2:ℝ)*t.1)
    exact le_mul_of_one_le_left (N.length_pos b).le one_le_two
  · intro I hI r w
    exact hu _ h₄ N rfl rfl r w false h₂

end

variable {N : Nets} {b : Bool} {D : ℝ}

private theorem finite_probability {Ω : Type} [MeasurableSpace Ω] (π : ProbabilityMeasure Ω) :
    SFinite π.toMeasure := inferInstance

theorem resample {F : Nets.Sample → ℝ} (hi : Integrable F Nets.law.toMeasure)
    (he : ∀ w, Root.phaseIn b w →
      Integrable (fun η => F (Nets.replaceHeight b w η)) Height.law.toMeasure →
      (∫ η, F (Nets.replaceHeight b w η) ∂Height.law.toMeasure) ≤ D) :
    (∫ w, F w ∂Nets.law.toMeasure) ≤ D := by
  have : SFinite Nets.law.toMeasure := finite_probability _
  have : SFinite Height.law.toMeasure := finite_probability _
  have hm := Nets.replaceHeight_law b
  have hq := hm.integrable_comp_of_integrable hi
  have hx := integral_map hm.measurable.aemeasurable
    (f := F) (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at hx
  simp only [Function.comp_def] at hq
  rw [hx, integral_prod _ hq]
  refine (integral_mono_ae hq.integral_prod_left (integrable_const D) ?_).trans_eq ?_
  · filter_upwards [Root.phaseIn_ae b, hq.prod_right_ae] with w hw hw'
    exact he w hw hw'
  · rw [integral_const, probReal_univ, one_smul]

variable {u : Test} {R : Local.Region u} {ν : Grid.Law} {z : Spacing → Spacing}
    {W : Grid.Window} {n : ℕ} {A h : ℝ}

def deviation (N : Nets) (b : Bool) (R : Local.Region u)
    (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window) (A h : ℝ)
    (n : ℕ) (c : ℝ) (x y : Point 2) (w : Nets.Sample) : ℝ :=
  |c ^ 2 * Probe.variation ν z (mesh n) u h x y -
    c ^ 2 * Root.recorded N b R ν z W A h n x y w|

theorem pair (s : Root.Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (hℓ : N.length b = n*h)
    (he : ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right, ∀ w, Root.phaseIn b w →
      let F := fun η => deviation N b R ν z W A h n (h^4) x y (Nets.replaceHeight b w η)
      Integrable F Height.law.toMeasure → (∫ η, F η ∂Height.law.toMeasure) ≤ D) :
    Root.PairBound R ν z W (Grid.heights N.k N.D) N.k A h n D := by
  intro x hx y hy
  obtain ⟨hi, hr⟩ := s.record hν b hℓ R z W x y
  let C := (h^4)^2 * Probe.variation ν z (mesh n) u h x y
  let F (w) := C - (h^4)^2 * Root.recorded N b R ν z W A h n x y w
  have hm : Integrable F Nets.law.toMeasure := (integrable_const C).sub (hi.const_mul _)
  have heq : (∫ w, F w ∂Nets.law.toMeasure) = C -
      (h^4)^2 * Root.paired R ν z W (Grid.heights N.k N.D) N.k A h n x y := by
    unfold F
    rw [integral_sub (integrable_const C) (hi.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, hr]
  rw [← heq]
  exact abs_integral_le_integral_abs.trans (resample (b := b) hm.abs (he x hx y hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end

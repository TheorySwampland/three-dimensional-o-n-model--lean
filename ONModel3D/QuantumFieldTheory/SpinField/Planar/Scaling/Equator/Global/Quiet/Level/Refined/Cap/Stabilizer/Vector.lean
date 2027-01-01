module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Test
import Mathlib.Tactic.Positivity

/-! The normalized scalar field and its vacuum perturbations use one motion and one comparison domain. This fixes the full complex response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric Filter MeasureTheory Real Critical Critical.Interaction
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Ratio (radius)
open Fast (vector)
open Cap.Mark (trial)
open Scalar (Test)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {c Δ t T b₀ δ i o : ℝ} {p₁ : ℝ × ℝ} {p₀ : ℂ}
    {d : Scalar.Law Q c Δ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}

local notation "W" => Table.net G p₁
local notation "s₀" => Level.orbit p₁
local notation "κ" => radius p₁

variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j d hΔ hT x p₁ t)

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Corner (circle)
open Read.Mix (direction)

variable {U : Motion H} {Ω : H} {v s u : ℝ}

def Actor (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (U : Motion H) (c : ℂ) (b : ℝ) :=
  U Ω = Ω ∧ ∀ A, IsOpen A → c ∉ A → conjugate U (M A) = M (circle c b '' A)

omit [TopologicalSpace.SeparableSpace H] [CompleteSpace H] in
theorem trial_move (h : U Ω = Ω) (α : ℂ) (x : H) :
    U (trial Ω α x) = trial Ω α (U x) := by
  rw [trial,trial,direction,direction,map_smul,← U.norm_map (Ω + α • x),map_add,h,map_smul]

omit [TopologicalSpace.SeparableSpace H] [CompleteSpace H] in
theorem response (h : U Ω = Ω) {F J : H → ℝ}
    (he : ∀ α : ℂ, ‖α‖ ≤ 1/2 → F (U (trial Ω α x)) = J (trial Ω α x)) :
    Echo.value F Ω (U x) = Echo.value J Ω x := by
  have hw (y : H) : Echo.weight (F ∘ U) y = Echo.weight F (U y) := by
    simp only [Echo.weight,Function.comp_apply,direction,U.norm_map,map_smul]
  refine Eq.trans ?_ (Echo.congr (F := F ∘ U) (J := J) he)
  simp only [Echo.value,Local.response,hw,map_add,map_sub,map_smul,h]

include hν hS hp hQ hn r in
theorem covariance {F J : H → ℝ} (z : ℂ) (hv : 0 < v) (a : Test Q c)
    (hread : ∀ U : Motion H, Actor (planeNet G.net) G.vacuum U z v →
      ∀ y : H, ReadingAt G y s₀ κ → ReadingAt G (U y) s₀ κ → F (U y) = J y) :
    F (vector j (a.circle d z hv)) = J (vector j a) ∧
    Echo.amplitude j G.vacuum F (a.circle d z hv) = Echo.amplitude j G.vacuum J a := by
  obtain ⟨U,hu,hj,hU⟩ := r.mirror z hv
  have he := hread U ⟨hu,hU⟩
  let a' := a.circle d z hv
  have hw : ‖a'.wave‖ = ‖a.wave‖ := by
    unfold a'
    rw [← a.circle_wave d z hv,LinearIsometryEquiv.norm_map]
  have hh : vector j a' = U (vector j a) := by
    rw [vector,vector,hw,hj]
    congr 1
    rw [map_smul,a.circle_wave d z hv]
  have ht (α : ℂ) (hα : ‖α‖ ≤ 1/2) := test hν hS hp hQ hn r a α hα
  have ht' (α : ℂ) (hα : ‖α‖ ≤ 1/2) := test hν hS hp hQ hn r a' α hα
  have h₀ := (ht' 0 (by norm_num)).1
  rw [hh] at h₀
  change F (vector j a') = _ ∧ Echo.amplitude j G.vacuum F a' = _
  rw [Echo.amplitude,Echo.amplitude,hw,hh]
  refine ⟨he _ (ht 0 (by norm_num)).1 h₀,congrArg _ (response (F := F) (J := J) hu ?_)⟩
  intro α hα
  have h₁ := (ht' α hα).2
  rw [hh,← trial_move hu] at h₁
  exact he _ (ht α hα).2 h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Sample
import Mathlib.Tactic.Positivity

/-! Every compact magnetic test and every small vacuum perturbation gives a new scene on the original disk and phase. -/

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

omit [TopologicalSpace.SeparableSpace H] in
theorem decay {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {Z : ℝ → H} {V : Set ℝ}
    {θ : ℝ} (h : Survey.Uniform M Ω Z V) (hθ : θ ∈ V) : Dyadic.Decay M (Z θ) Ω := by
  intro n R hR
  obtain ⟨A,γ,hA,hγ,he⟩ := h.common n hR
  exact ⟨A,γ,hA,hγ,he.mono fun _ hh _ _ _ hw => hh _ _ _ hw θ hθ⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem decay_comp {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {Z : ℝ → H}
    {F : H → H} {V : Set ℝ} {θ : ℝ} (h : Survey.Uniform M Ω (F ∘ Z) V)
    (hθ : θ ∈ V) : Dyadic.Decay M (F (Z θ)) Ω := by
  have hf := decay (Z := F ∘ Z) h hθ
  rw [Function.comp_apply] at hf
  exact hf

def Prepared (G : Ground H) (v : H) : Prop :=
  ∀ l : ℝ, 0 < l → ∃ A, Fast.Ready (placed (planeNet G.net) l (ball 0 6)) G.vacuum v A

include r in
theorem from_ready {v : H} (h : Prepared G v) (hd : Dyadic.Decay W v G.vacuum) :
    ReadingAt G v s₀ κ := by
  have m := r.record.sample
  obtain ⟨U,k,g,hc,_,f⟩ := m.frame
  have hs := m.state.scale
  obtain ⟨_,hh⟩ := h _ hs
  exact at_disk (all_disk m.state.net h) m.state m.slit hh.unit (f _ hs).2.vacuum
    (ratio_mem m.patch) m.ordinary hd

omit [TopologicalSpace.SeparableSpace H] in
theorem perturbed {v : H} {α : ℂ} (hΩ : ‖G.vacuum‖ = 1)
    (hα : ‖α‖ ≤ 1/2) (h : Prepared G v) : Prepared G (trial G.vacuum α v) := by
  intro l hl
  obtain ⟨_,hh⟩ := h l hl
  exact ⟨_,Cap.Mark.ready hΩ hα hh⟩

include hν hS hp hQ hn r

variable {b : Test Q c} {θ : ℝ} (w : ℂ) (hb : b.Good θ)
include hb

theorem ready_arc : Prepared G (Arc.path j b d w θ) := by
  intro l hl
  have m := r.record.sample
  obtain ⟨U,k,g,_,_,f⟩ := m.frame
  obtain ⟨_,hv,_,D,hD⟩ := Arc.regular hν hS hp hQ hn hΔ g r.record.supply
    r.lower m.state.net m.state.circles m.slit (f _ hl).2.vacuum hl w hb
  exact ⟨D,hD θ (mem_of_mem_nhds hv)⟩

theorem decay_arc : Dyadic.Decay W (Arc.path j b d w θ) G.vacuum := by
  have m := r.record.sample
  obtain ⟨U,k,g,_,_,f⟩ := m.frame
  have hs := m.state.scale
  obtain ⟨_,hv,hd,_⟩ := Arc.regular hν hS hp hQ hn hΔ g r.record.supply
    r.lower m.state.net m.state.circles m.slit (f _ hs).2.vacuum hs w hb
  exact decay hd (θ := θ) (mem_of_mem_nhds hv)

theorem decay_trial {α : ℂ} (hα : ‖α‖ ≤ 1/2) :
    Dyadic.Decay W (trial G.vacuum α (Arc.path j b d w θ)) G.vacuum := by
  have m := r.record.sample
  obtain ⟨U,k,g,hc,_,f⟩ := m.frame
  obtain ⟨_,hv,hd,_,_⟩ := Cap.Mark.regular (q := 2*Δ) (θ := θ) hν hS hp hQ hn hΔ g r.record.supply
    r.lower m.state m.slit (f _ m.state.scale).2 hc hα w hb
  exact decay_comp (F := trial G.vacuum α) (Z := Arc.path j b d w)
    hd (θ := θ) (mem_of_mem_nhds hv)

theorem path_reading {α : ℂ} (hα : ‖α‖ ≤ 1/2) :
    ReadingAt G (Arc.path j b d w θ) s₀ κ ∧
    ReadingAt G (trial G.vacuum α (Arc.path j b d w θ)) s₀ κ := by
  have h₁ := ready_arc hν hS hp hQ hn r w hb
  have h₀ := from_ready r h₁ (decay_arc hν hS hp hQ hn r w hb)
  exact ⟨h₀,from_ready r (perturbed h₀.scene.vacuum hα h₁)
    (decay_trial hν hS hp hQ hn r w hb hα)⟩

omit hb in
theorem test (a : Test Q c) (α : ℂ) (hα : ‖α‖ ≤ 1/2) :
    ReadingAt G (vector j a) s₀ κ ∧ ReadingAt G (trial G.vacuum α (vector j a)) s₀ κ := by
  obtain ⟨b,w,hb,he,_⟩ := Arc.route j a d one_pos
  rw [← he]
  exact path_reading hν hS hp hQ hn r w hb hα

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end

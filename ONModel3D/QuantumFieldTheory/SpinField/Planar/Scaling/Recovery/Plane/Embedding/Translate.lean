module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Move

/-! A moving lattice translation carries every strongly realized
complex reading to the translated magnetic reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Critical Scaling Strong Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics (shift)
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2}

theorem translate_field (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (b : Site) (σ : SpinConfiguration 2) :
    Mesh.field S z a (shift b σ) = move (location a b) (Mesh.field S z a σ) := by
  have ht := ((lattice_scaled hS z) a).2
  symm
  apply ContinuousLinearMap.ext
  intro f
  have hh := (Equiv.addLeft b).hasSum_iff.mpr
    (ht σ (f.compSubConstCLM ℝ (location a b)))
  refine (hh.congr_fun ?_).unique (ht (shift b σ) f)
  intro y
  have hy : (fun i => a.val * ((b+y) i : ℝ)) - location a b =
      (fun i => a.val * (y i : ℝ)) := by
    funext i
    change a.val * ((b+y) i : ℝ) - a.val * (b i : ℝ) = _
    simp [mul_add]
  simp only [Function.comp_apply,Equiv.coe_addLeft,SchwartzMap.compSubConstCLM_apply,hy,shift]

variable (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    {b : ℕ → Site} {v : Point 2}

include r hν hS ha hl in
theorem shifted (hv : Tendsto (fun n => location (a n) (b n)) atTop (𝓝 v)) :
    Realization ρ ν.toMeasure μ (fun n => shift (b n) ∘ π n) (move v ∘ G)
      (fun n => Mesh.field S z (a n)) := by
  refine ⟨fun n => (Thermal.Bond.shift_preserves hν (b n)).comp (r.mesh n),
    (stationary hν hS ha hl v).comp r.field,r.measurable,fun f => ?_⟩
  simp only [Function.comp_apply,translate_field hS]
  exact shifting_eval r hl hv f

theorem composed {Ξ Ω A : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace A]
    {ρ : Measure Ξ} {ν : Measure Ω} {τ : Measure A} {s : Ξ → Ω} {t : Ω → A}
    (hs : MeasurePreserving s ρ ν) (ht : MeasurePreserving t ν τ) (x : Lp ℂ 2 τ) :
    pull hs (pull ht x) = pull (ht.comp hs) x := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ hs).trans
    ((hs.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x ht)).trans
      (Lp.coeFn_compMeasurePreserving x (ht.comp hs)).symm)

theorem translated (hv : Tendsto (fun n => location (a n) (b n)) atTop (𝓝 v))
    {x : Lp ℂ 2 μ.toMeasure} {u : ℕ → Lp ℂ 2 ν.toMeasure}
    (hu : Tendsto (fun n => pull (r.mesh n) (u n)) atTop (𝓝 (pull r.field x))) :
    Tendsto (fun n => pull (r.mesh n) (pull (Thermal.Bond.shift_preserves hν (b n)) (u n)))
      atTop (𝓝 (pull r.field (pull (stationary hν hS ha hl v) x))) := by
  simp only [composed]
  exact relocate r (shifted r hν hS ha hl hv) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end

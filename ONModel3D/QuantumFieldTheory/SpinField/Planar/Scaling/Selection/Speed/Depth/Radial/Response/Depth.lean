module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Response.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Response.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Aligned

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Critical Filter MeasureTheory NonGaussian Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Submodule ℝ E} {z : ℝ → E} {Y : ℝ → FieldLaw 2} {Q : FieldLaw 2}
    {b : ℝ → ℝ} {t₀ η β γ s₀ ℓ B C : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem PeakReading.depth
    (h : PeakReading (law ν S (probeUnit ν S p) ∘ spacing) Q b t₀ η γ U z)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hβ' : β < 1) (hγ : β < γ) (hη : 0 < η)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (hH : Envelope (exponential b t₀ η) ℓ)
    (hv : ∀ i, Bound (exponential b t₀ η) β (measurement ν S p i ∘ spacing))
    (hC : 0 < C) (hz : ∀ᶠ u in atTop, ‖z u‖ ≤ C*(exponential b t₀ η u + error β u))
    (s₀ : ℝ) :
    let l := visit ν S p Q s₀ ℓ
    let w := cost (exponential b t₀ η) β s₀ ℓ
    MeshReading l w (error β ∘ time s₀ ℓ) U (z ∘ time s₀ ℓ) ∧
      (∃ K : ℝ, 1 ≤ K ∧ Uniform l w K) ∧ Reserve l w ∧
      ∀ ξ : ℝ, β < ξ → ∃ D : ℕ → ℝ, Common l w D ∧
        (∀ᶠ n in l, D n ≤ (time s₀ ℓ n)^ξ) ∧
        ∀ n m, D n ≤ (Nat.dist n m:ℝ) + D m := by
  let l := visit ν S p Q s₀ ℓ
  let w := cost (exponential b t₀ η) β s₀ ℓ
  have hl : l ≤ atTop := inf_le_left
  have : l.IsCountablyGenerated := probe_visit_countablyGenerated hν hS hp (vanishing_mesh _ hℓ) _
  have hw : ∀ n, 0 < w n := fun _ => add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _)
  have hpw : Meet.PositiveScale l w :=
    ⟨.of_forall hw,(hH.tendsto_cost s₀ hℓ hβ).mono_left hl⟩
  have hm := h.mesh hν hS hp hℓ hβ hβ' hγ hη hb hB hH hv hC hz s₀

  obtain ⟨K,hK,hun⟩ := hm.uniform hl hw (near_error hl hℓ hβ hβ' s₀)
    (fun _ => le_add_of_nonneg_left (hH.nonneg _)) hC ((tendsto_time s₀ hℓ).eventually hz)
  have hr : Reserve l w := fun P hP =>
    (hun.interior (zero_lt_one.trans_le hK) P).probe hν hS hp hℓ hβ hβ' hH hv hP
  refine ⟨hm,⟨K,hK,hun⟩,hr,fun ξ hξ => ?_⟩
  have ht : ∀ᶠ n in l, 0 ≤ (time s₀ ℓ n)^ξ :=
    (((tendsto_time s₀ hℓ).mono_left hl).eventually_ge_atTop 0).mono
      fun _ h' => Real.rpow_nonneg h' _
  exact hun.aligned hpw hr hK hw hl ht ((hH.window_rpow s₀ hℓ hβ hξ).mono hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end

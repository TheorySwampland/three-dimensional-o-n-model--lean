module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Probe

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth

open Asymptotics Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {H G : ℝ → ℝ} {β : ℝ}

theorem bound {f : ℝ → ℝ} (h : ∀ᶠ t in atTop, H t ≤ G t) (hf : Bound H β f) :
    Bound G β f := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,h] with t ht he
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left (add_le_add_left he _) hC)⟩

/-- A single majorant gives arbitrarily many windows of depth
before the next exit for every mesh and every cluster point. -/
theorem depth
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hH : Envelope H 1) (hβ : 0 < β) (hβ' : β < 1)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing)) :
    ∃ G : ℝ → ℝ, (∀ᶠ t in atTop, H t ≤ G t) ∧ (∀ ℓ > (0:ℝ), Envelope G ℓ) ∧
      (∀ i, Bound G β (measurement ν S p i ∘ spacing)) ∧
      ∀ (Q : FieldLaw 2) (s₀ ℓ : ℝ), 0 < ℓ →
      let l := visit ν S p Q s₀ ℓ
      let w := cost G β s₀ ℓ
      Uniform l w 2 ∧ Reserve l w ∧
      ∀ ξ : ℝ, β < ξ → ∃ D : ℕ → ℝ, Common l w D ∧
        (∀ᶠ n in l, D n ≤ (time s₀ ℓ n)^ξ) ∧
        ∀ n m, D n ≤ (Nat.dist n m:ℝ) + D m := by
  obtain ⟨G,hg,hen,hU⟩ := envelope hH
  have hb := fun i => bound hg (hv i)
  refine ⟨G,hg,hen,hb,fun Q s₀ ℓ hℓ => ?_⟩
  have hH := hen _ hℓ
  let l := visit ν S p Q s₀ ℓ
  let w := cost G β s₀ ℓ
  have hl : l ≤ atTop := inf_le_left
  have : l.IsCountablyGenerated := probe_visit_countablyGenerated hν hS hp (vanishing_mesh _ hℓ) _
  have hw : ∀ n, 0 < w n := fun _ => add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _)
  have hpw : Meet.PositiveScale l w :=
    ⟨.of_forall hw,(hH.tendsto_cost s₀ hℓ hβ).mono_left hl⟩
  have hun : Uniform l w 2 := by
    intro k
    filter_upwards [(hU s₀ ℓ hℓ k).filter_mono hl,near_error hl hℓ hβ hβ' s₀ k] with n he ht i hi
    exact (add_le_add (he i hi) (ht i hi)).trans_eq (mul_add _ _ _).symm
  have hK : (1:ℝ) ≤ 2 := one_le_two
  have hr : Reserve l w := fun P hP =>
    (hun.interior (zero_lt_one.trans_le hK) P).probe hν hS hp hℓ hβ hβ' hH hb hP
  refine ⟨hun,hr,fun ξ hξ => ?_⟩
  have ht : ∀ᶠ n in l, 0 ≤ (time s₀ ℓ n)^ξ :=
    (((tendsto_time s₀ hℓ).mono_left hl).eventually_ge_atTop 0).mono
      fun _ h' => Real.rpow_nonneg h' _
  exact hun.aligned hpw hr hK hw hl ht ((hH.window_rpow s₀ hℓ hβ hξ).mono hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Collapse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Elimination

/-! # A common stress line and a strict prediction gap for both cubic types -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {c : Part} {Y Z : Local c n}

open Shell.Visitor (Schedule Uniform physical)

open Construction.Displacement.Report (SingleBox)

theorem cubic_range (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ c, ClosedAt ν (magneticTests z) c p ∧
      Visible ν z (magneticProbe K Δ B) c p := by
  obtain ⟨δ,hδ,hc⟩ := gap hν hS h ht hB hb hs
  obtain ⟨q,hq,hq',hv⟩ := Gap.Visitor.uniform hν hS h ht hs hB hb
  refine ⟨min (3+δ) q,lt_min (lt_add_of_pos_right _ hδ) hq,
    (min_le_right ..).trans hq',fun c => ?_⟩
  exact ⟨(hc c).mono (min_le_left ..),
    ((hv c).calibrated hν hS h hB).mono (min_le_right ..)⟩

/-- The degree can be chosen independently of the lattice sequence,
the schedule and the insertion. Every sequence of observables at
this degree is represented by the same two physical polarizations
modulo null sources. Each coefficient is measured on its own mesh. -/
theorem cubic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ (n : ℕ → ℕ) (hn : Tendsto n atTop atTop),
      ∃ (R : ℕ → ℕ+) (C : ℝ) (hr : Schedule Δ B z (mesh ∘ n) R C),
        Magnetic.Matched ν z Δ B n R ∧ Uniform ν z K Δ B (mesh ∘ n) R ∧
        ∀ c, ∃ Y : Local c n, Y.X = (PointSource.stress hn hr (polarization c)).X ∧
          Y.Degree 3 ∧ Y.Presents ν z (magneticProbe K Δ B) 1 ∧
          ∀ Z : Local c n, Z.Degree p → Z.Degree 3 ∧
            ∀ (k : ℕ → ℕ) (t : ℝ), 0 < t → Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t) →
              (Z.perturb 1 (Y.scale (Z.read ν Δ k))).source.Null := by
  obtain ⟨q,hq,hq',he⟩ := cubic_range hν hS h ht hB hb hs
  refine ⟨q,hq,hq',fun n hn => ?_⟩
  obtain ⟨R,C,hr,hm,hu,_⟩ := Magnetic.select_matched_uniform hν hS h ht B hn
    (P := fun _ _ _ => True) (fun _ => .of_forall fun _ => .of_forall fun _ => trivial)
  refine ⟨R,C,hr,hm,hu,fun c => ?_⟩
  obtain ⟨Y,hY,hd,hy⟩ := representative hν hS h hn hr hu c
  obtain ⟨hc,hv⟩ := he c
  refine ⟨Y,hY,hd,hy,fun Z hz => ⟨?_,?_⟩⟩
  · exact collapse hν hS h ht hB hb hq.le hc hv hn hz hd hy
  exact fun _ _ ht' hk => projected_null hν hS h ht hB hb hq.le hc hv hn hz hd hy ht' hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end

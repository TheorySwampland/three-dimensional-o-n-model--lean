module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Test

/-! # The sharp cubic exponent and a criterion for magnetic invisibility -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic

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

variable {m : ℕ} {y : Config 2 m} {q : ℕ → Fin m → Site}

open Construction.Displacement.Report (SingleBox)
variable {k : ℕ → ℕ} {t a : ℝ}

theorem read_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hv : Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop) (hd : Z.source.Degree p)
    (ht' : 0 < t) (hk : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t)) :
    Z.Presents ν z (magneticProbe K Δ B) a ↔ Tendsto (Z.read ν Δ k) atTop (𝓝 (-a)) := by
  have hs := single_of_magnetic hν hS h hB hb
  exact ⟨fun hZ => hZ.read_limit_of_ray hn
    (hs.continuous c _ (rayConfig_injective c ht')) (hs.ray c ht')
    (spinKernelLimit_of_conformal hν hS h 2) h.normalization ht' hk,
    presents_of_read hν hS h ht hB hb hv hn hd ht' hk⟩

theorem null_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν)
    (hc : ClosedAt ν (magneticTests z) c p) (hv : Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop) (hd : Z.source.Degree p)
    (ht' : 0 < t) (hk : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t)) :
    Z.source.Null ↔ Tendsto (Z.read ν Δ k) atTop (𝓝 0) := by
  refine ⟨read_zero hν hS h ht hB hb hs hn ht' hk,fun hz => ?_⟩
  have hp := presents_of_read hν hS h ht hB hb hv hn hd ht' hk
    (a := 0) (by rw [neg_zero]; exact hz)
  exact null_of_closed (predictionComparison ht) hc hn hd (hp.invisible hν hS h hn)

/-- Each cubic type has a non-null degree-three representative.
There is no other non-null degree up to the common threshold.
At this threshold one antipodal reading at any positive scale ratio
already decides whether an insertion is null. -/
theorem spectrum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ (n : ℕ → ℕ), Tendsto n atTop atTop →
      ∀ c, (∃ Y : Local c n, Y.Degree 3 ∧ ¬Y.source.Null) ∧
        ∀ Z : Local c n, Z.source.Degree p →
          Z.Degree 3 ∧
          (Z.source.Null ↔ ∃ d : ℝ, d < 3 ∧ Z.source.Degree d) ∧
          (Z.source.Null ↔ Z.Invisible ν (magneticTests z)) ∧
          ∀ (k : ℕ → ℕ) (t : ℝ), 0 < t → Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t) →
            (Z.source.Null ↔ Tendsto (Z.read ν Δ k) atTop (𝓝 0)) := by
  obtain ⟨p,hp,hp',he⟩ := cubic_range hν hS h ht hB hb hs
  refine ⟨p,hp,hp',fun n hn c => ?_⟩
  obtain ⟨hc,hv⟩ := he c
  obtain ⟨R,C,hr,_,hu,_⟩ := Magnetic.select_matched_uniform hν hS h ht B hn
    (P := fun _ _ _ => True) (fun _ => .of_forall fun _ => .of_forall fun _ => trivial)
  obtain ⟨Y,_,hy,hY⟩ := representative hν hS h hn hr hu c
  have h₁ := unit_ratio hn
  constructor
  · refine ⟨Y,hy,fun hn' => ?_⟩
    have hR := (read_iff hν hS h ht hB hb hv hn (hy.source.mono hp.le) one_pos h₁).mp hY
    have h₀ := read_zero hν hS h ht hB hb hs hn one_pos h₁ hn'
    exact (by norm_num : -(1:ℝ) ≠ 0) (tendsto_nhds_unique hR h₀)
  intro Z hd
  refine ⟨collapse hν hS h ht hB hb hp.le hc hv hn (degree_of_source ht hn hd) hy hY,
    ⟨fun hz => ⟨0,by norm_num,hz.degree _⟩,?_⟩,
    ⟨?_,null_of_closed (predictionComparison ht) hc hn hd⟩,
    fun _ _ ht' hk => null_iff hν hS h ht hB hb hs hc hv hn hd ht' hk⟩
  · rintro ⟨d,hd',hz⟩
    exact below hν hS h ht hB hb hs hn hd' hz
  intro hz
  have h₀ := read_zero hν hS h ht hB hb hs hn one_pos h₁ hz
  have hP := presents_of_read hν hS h ht hB hb hv hn hd one_pos h₁
    (a := 0) (by rw [neg_zero]; exact h₀)
  exact hP.invisible hν hS h hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic
end

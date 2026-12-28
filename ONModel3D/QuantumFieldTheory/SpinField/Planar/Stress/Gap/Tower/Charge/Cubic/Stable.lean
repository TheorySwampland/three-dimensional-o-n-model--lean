module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Kernel

/-! # Scale independence of cubic readings on a compact interval -/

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
variable {k : ℕ → ℕ} {u v : ℝ}

theorem stable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hv : Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p)
    (hu : 0 < u) (hk : ∀ᶠ j in atTop, (k j : ℝ) / n j ∈ Set.Icc u v) :
    Tendsto (fun j => Z.read ν Δ k j - Z.read ν Δ n j) atTop (𝓝 0) := by
  have hs := single_of_magnetic hν hS h hB hb
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ,hψ,a,ha⟩ := hv _ (hn.comp hφ) _ (hd.along hφ)
  have hξ := hφ.comp hψ.tendsto_atTop
  obtain ⟨t,ht,θ,hθ,hθ'⟩ := isCompact_Icc.tendsto_subseq'
    (x := fun j => (k (φ (ψ j)) : ℝ) / n (φ (ψ j))) (hξ.eventually hk).frequently
  have hr := ha.along hθ.tendsto_atTop
  have ht' := hu.trans_le ht.1
  have hm := hn.comp (hξ.comp hθ.tendsto_atTop)
  have h₁ := hr.read_limit_of_ray hm (hs.continuous c _ (rayConfig_injective c ht'))
    (hs.ray c ht') (spinKernelLimit_of_conformal hν hS h 2) h.normalization ht'
    (k := k ∘ φ ∘ ψ ∘ θ) hθ'
  have h₂ := hr.read_limit_of_ray hm (hs.continuous c _ (rayConfig_injective c one_pos))
    (hs.ray c one_pos) (spinKernelLimit_of_conformal hν hS h 2) h.normalization
    one_pos (unit_ratio hm)
  exact ⟨ψ ∘ θ,by simpa only [sub_self] using! h₁.sub h₂⟩

abbrev moving (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (k : ℕ → ℕ) :
    Letter n → ℕ → ℝ :=
  Sum.elim (fun _ _ => 1) (fun Z => -Z.2.read ν Δ k)

theorem coefficient_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hv : ∀ c, Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop) {l : Letter n} (hl : Allowed p l)
    (hu : 0 < u) (hk : ∀ᶠ j in atTop, (k j : ℝ) / n j ∈ Set.Icc u v)
    {a : ℝ} (ha : Tendsto (moving ν Δ k l) atTop (𝓝 a)) :
    Tendsto (coefficient ν Δ l) atTop (𝓝 a) := by
  rcases l with i|⟨c,Z⟩
  · exact ha
  have ht := ha.add (stable hν hS h hB hb (hv c) hn (Z := Z) hl hu hk)
  rw [add_zero] at ht
  refine ht.congr fun j => ?_
  simp only [moving,coefficient,Sum.elim_inr,Pi.neg_apply]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic
end

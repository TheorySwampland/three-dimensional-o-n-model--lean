module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Below

/-! # A single antipodal magnetic test detects the cubic prediction class -/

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
variable {k : ℕ → ℕ} {t : ℝ}

theorem degree_of_source (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : Z.source.Degree p) : Z.Degree p := by
  have he : ∀ Y : Local c (fun j => ⌊(1:ℝ)*n j⌋₊), Y.X = Z.X → Y.Degree p :=
    fun _ hY => zoom_degree hn one_pos (predictionComparison ht) hd hY
  rw [show (fun j => ⌊(1:ℝ)*n j⌋₊) = n from
    funext fun j => by rw [one_mul,Nat.floor_natCast]] at he
  exact he Z rfl

theorem below (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) (hn : Tendsto n atTop atTop) (hp : p < 3)
    (hd : Z.source.Degree p) : Z.source.Null := by
  have hi := Gap.Visitor.invisible_below hν hS h ht hs
    (WardFlux.Single.legLaw hν hS h hB hb) hn hp (degree_of_source ht hn hd)
  exact Charge.null hν hS h ht hB hb hs hn (hd.mono hp.le) hi

theorem read_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) (hn : Tendsto n atTop atTop)
    (ht' : 0 < t) (hk : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t))
    (hz : Z.source.Null) : Tendsto (Z.read ν Δ k) atTop (𝓝 0) := by
  have hp := Gap.Visitor.presents_below hν hS h ht hs
    (WardFlux.Single.legLaw hν hS h hB hb) hn (by norm_num : (0:ℝ)<3)
    (degree_of_source ht hn (Z := Z) (hz.degree 0)) (magneticProbe K Δ B)
  have hs' := single_of_magnetic hν hS h hB hb
  simpa only [neg_zero] using hp.read_limit_of_ray hn
    (hs'.continuous c _ (rayConfig_injective c ht')) (hs'.ray c ht')
    (spinKernelLimit_of_conformal hν hS h 2) h.normalization ht' hk

theorem presents_of_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hv : Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop) (hd : Z.source.Degree p)
    (ht' : 0 < t) (hk : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t))
    {a : ℝ} (hr : Tendsto (Z.read ν Δ k) atTop (𝓝 (-a))) :
    Z.Presents ν z (magneticProbe K Δ B) a := by
  have hs := single_of_magnetic hν hS h hB hb
  intro J d hd'
  by_contra! hf
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ,hψ,b,hy⟩ := hv _ (hn.comp hφ.tendsto_atTop) _
    ((degree_of_source ht hn hd).along hφ.tendsto_atTop)
  have hθ := (hφ.comp hψ).tendsto_atTop
  have hl := hy.read_limit_of_ray (hn.comp hθ)
    (hs.continuous c _ (rayConfig_injective c ht')) (hs.ray c ht')
    (spinKernelLimit_of_conformal hν hS h 2) h.normalization ht'
    (k := k ∘ φ ∘ ψ) (hk.comp hθ)
  have he : b = a := neg_injective (tendsto_nhds_unique hl (hr.comp hθ))
  subst b
  obtain ⟨j,hj⟩ := (hy J d hd').exists
  exact hφ' (ψ j) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic
end

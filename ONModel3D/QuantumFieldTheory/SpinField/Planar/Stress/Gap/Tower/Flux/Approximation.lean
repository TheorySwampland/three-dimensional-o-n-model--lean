module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Cross

/-! # A shrinking lattice representative of the homogeneous conformal flux -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Visitor (unitShell compact_unitShell)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {V : ι → PointSource n}
    {i : ι} {τ : Fin 3 × Fin 3 → ι} {A : Point 2 → Tensor} {k : ℕ}
    {t p : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : PointSource.Collection ι} {m : ℕ}


open Shell.Visitor (Schedule)
open WardFlux.Single (Killing)

variable {ρ : ι → ι} {Δ B C : ℝ} {z : Spacing → Spacing} {R : ℕ → ℕ+}
    {v : Point 2 → Point 2}

theorem readsMirror (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hJ : PointSource.Joint ν V H)
    (hρ : ∀ a j, (V (ρ a)).X j = flip ((V a).X j))
    (hA : ContinuousOn A unitShell) (k : ℕ) (i : ι) (τ : Fin 3 × Fin 3 → ι) :
    ReadsMirror ν n (F V i τ A k)
      (fun t h => Real.sqrt (cross H i τ A k t ρ i τ A k t h)) := by
  intro t h ht hsep β hβ s hs
  exact (cross_limit hν hn hJ hρ ht hA k i τ ht hA k i τ
    (by linarith : t+t < h) hβ hs).sqrt

theorem approximation_of_cross (hν : IsFreeBoundaryState betaChi ν)
    (hw : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hJ : PointSource.Joint ν V H)
    (hρ : ∀ a j, (V (ρ a)).X j = flip ((V a).X j))
    (hi : (V i).Singlet) (hd : (V i).Degree p)
    (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hτ : ∀ c, (V (τ c)).X = (PointSource.stress hn hs (Insertion.pair c)).X)
    (hE : Charge.Empty H τ) (hV : ContDiff ℝ ∞ v) (hK : Killing v)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, v (q • x) = q^k • v x) :
    ∃ D L : ℝ, Approximation ν n (p+1-k) D L
      (F V i τ (Charge.weight v Visitor.cutoff) k) (outer n) := by
  have hA := (Charge.weight_continuous hV.continuous).continuousOn (s := unitShell)
  obtain ⟨D,hD,h₀⟩ := initial hw hn hi hd hs hτ hA k
  refine (readsMirror hν hn hJ hρ hA k i τ).approximation hν hw hn hD h₀ ?_
  intro t h ht hh
  exact congrArg Real.sqrt (hE.cross hν hn hJ hρ i hV hK hv ht hh ht hh)

/-- The wall cost and its radius threshold belong to the original lattice
sequence. All the continuum kernels in this criterion may vary with the
selected subsequence. -/
theorem approximation_of_subsequence (hν : IsFreeBoundaryState betaChi ν)
    (hw : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hρ : ∀ a j, (V (ρ a)).X j = flip ((V a).X j))
    (hi : (V i).Singlet) (hd : (V i).Degree p)
    (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hτ : ∀ c, (V (τ c)).X = (PointSource.stress hn hs (Insertion.pair c)).X)
    (hE : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (H : PointSource.Collection ι),
        PointSource.Joint ν (fun a => (V a).along (hφ.comp hψ).tendsto_atTop) H ∧
          Charge.Empty H τ)
    (hV : ContDiff ℝ ∞ v) (hK : Killing v)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, v (q • x) = q^k • v x) :
    ∃ D L : ℝ, Approximation ν n (p+1-k) D L
      (F V i τ (Charge.weight v Visitor.cutoff) k) (outer n) := by
  have hA := (Charge.weight_continuous hV.continuous).continuousOn (s := unitShell)
  obtain ⟨D,hD,h₀⟩ := initial hw hn hi hd hs hτ hA k
  refine approximation_from_limits hν hw hn hD h₀ ?_
  intro φ hφ
  obtain ⟨ψ,hψ,K,hJ,he⟩ := hE φ hφ
  let Y := fun a => (V a).along (hφ.comp hψ).tendsto_atTop
  have hy : ∀ a j, (Y (ρ a)).X j = flip ((Y a).X j) := fun a j => hρ a (φ (ψ j))
  have hn' := hn.comp (hφ.comp hψ).tendsto_atTop
  refine ⟨ψ,hψ,_,readsMirror hν hn' hJ hy hA k i τ,?_⟩
  intro t h ht hh
  exact congrArg Real.sqrt (he.cross hν hn' hJ hy i hV hK hv ht hh ht hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Local

/-! The Ward comparison may be made solely with the physical tensor
tested against the lattice velocity gradient. The divergence and edge
insertions in the subsequent bounds are projections of that same tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Speed (spacing error exponential)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ} {a : Spacing} {B : ℝ}

def deformation (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (U : Raw)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (W : Window n) : ℝ :=
  ∑' x, weight ν a f x * (a.val ^ 3 *
    ∑' y, W.χ x y * ∑ j, ∑ i, diff a i (W.v x j) y * moment ν l x (tensor a U i j) y)

namespace Partition

variable {P : Partition a} {U : Raw} {l : Fin n → Fin 2} {f : Fin n → RealTest}

/-- The partition is only needed at the tuples carrying sampling mass. -/
theorem paired_eq (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (l : Fin n → Fin 2) (W : Window n)
    (hc : ∀ x, weight ν a f x ≠ 0 → P.Covers W x) :
    (P.insertion U).paired ν l f W.mask = deformation ν a U l f W := by
  apply tsum_congr
  intro x
  by_cases hx : weight ν a f x = 0
  · simp only [hx, zero_mul]
  apply congrArg (weight ν a f x * ·)
  rw [cutoff a (W.χ x) (W.v x) l x hν hU (W.finite x)]
  exact P.expand W x (hc x hx) (fun c => moment ν l x (observable a U c))

/-- The local inequalities refer to the actual shifted tensor or its
centered divergence. The decomposition of the velocity gradient itself
uses only the sitewise coefficients of the partition. -/
def Controls (P : Partition a) (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (b : ℝ → ℝ) (t₀ t κ τ L C E : ℝ) : Prop :=
  ∃ (W : Window n) (m : Fin n → Fin 2),
    (∀ x, weight ν a f x ≠ 0 → P.Covers W x) ∧
    |transported ν a l f - deformation ν a U l f W| ≤ C * E ∧
    ∀ x, weight ν a f x ≠ 0 → ∀ j k, k ∈ P.levels → ∀ z ∈ (P.shell k).offsets,
      ∃ s ≥ t₀, |s - t| ≤ k * τ + L ∧
        |(P.shell k).r ^ 3 * (P.shell k).length * (W.mask x j k z *
            moment ν l x (observable a U (P.channel k)) (P.anchor k (x j) + z)) -
          (P.shell k).b z * spinMoment ν l x| ≤
          C * spinMoment ν m x * ((b s + E) * Real.exp (-κ * (k * τ)))

theorem Controls.local {b : ℝ → ℝ} {t₀ t κ τ L C E : ℝ}
    (h : P.Controls ν U l f b t₀ t κ τ L C E) (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) :
    (P.insertion U).Local ν l f b t₀ t κ τ L C E := by
  obtain ⟨W, m, hc, hw, hl⟩ := h
  exact ⟨m, W.mask, by rwa [paired_eq hν hU l W hc], hl⟩

end Partition

variable {S : LatticeFamily} {p : RealTest} {U : ℝ → Raw} {t₀ β ξ γ κ τ η L C : ℝ}

/-- The field U is allowed to depend on real time. No common choice of
annuli at different times and no regularity of U in time are needed. -/
theorem bound_of_stress (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hη : 0 ≤ η) (hκ : η < κ) (hτ : 0 < τ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hB : ∀ t ≥ t₀, signal U t ≤ B) (hβ : β ≤ 1) (hβξ : β < ξ) (hγ : 0 < γ)
    (hU : ∀ᶠ t in atTop, ∃ r K, Construction.Mesh.Local ν (U t) r K)
    (h : ∀ᶠ t in atTop, ∃ P : Partition (spacing t),
      P.Controls ν (U t) i.l i.f (signal U) t₀ t κ τ L C (error ξ t ^ γ) ∧
      P.Controls ν (U t) (fun _ => 0) (fun _ : Fin 2 => p) (signal U)
        t₀ t κ τ L C (error ξ t ^ γ)) :
    Speed.Bound (exponential (signal U) t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  refine bound_of_local hν hS hp i hη hκ hτ hL hC (fun t _ => signal_nonneg U t)
    hB hβ hβξ hγ ?_
  filter_upwards [hU, h] with t ht h'
  obtain ⟨r, K, hK⟩ := ht
  obtain ⟨P, hf, hg⟩ := h'
  exact ⟨P.insertion (U t), hf.local hν hK, hg.local hν hK⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
end

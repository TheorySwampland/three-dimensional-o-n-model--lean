module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Band

/-!
# The reading of the error by spin words

Every lattice limit has the given kernel on words with at most one
bond. The reading of the bond minus the pair then converges without a
subsequence, to the error of the continuum splitting at a fixed width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open PointSplitting (displacement reach)
open scoped Topology
open Stress.Fixed.Gap (Quiet magneticTests pairing pairing_smul band band_distinct band_compact
  withCenter)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Lattice.Bound (IsLimit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}
    {m n J : ℕ} {a : ℕ → Spacing} {p : ℕ → ℕ} {h₀ δ : ℝ} {l : Fin n → Fin 2}

/-- Every lattice limit agrees with G on words with one bond and spins. -/
def SingleAgrees (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (G : Mixed) : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a → ∀ H : Mixed, IsLimit ν z a H →
    ∀ n (i : Fin 3) (l : Fin n → Fin 2) (x : Config 2 (n + 1)), Function.Injective x →
      H (n + 1) (Fin.cons (vector i) (spin ∘ l)) x = G (n + 1) (Fin.cons (vector i) (spin ∘ l)) x

/-- The spin words of G are those of the magnetic kernel. -/
def ExtendsSpin (K : Kernel 2) (G : Mixed) : Prop :=
  ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x → G n (spin ∘ l) x = K n l x

/-- The error of the continuum splitting with the current at the origin. -/
def defect (G : Mixed) (Δ B : ℝ) (i : Fin 3) (h₀ : ℝ) (l : Fin n → Fin 2) (y : Config 2 n) : ℝ :=
  G (n + 1) (Fin.cons (vector i) (spin ∘ l)) (Fin.cons 0 y) -
    Multiple.splitPair G Δ B h₀ (axis i) 0 (spin ∘ l) y

theorem defect_small (hU : Multiple.HasUniformSplitting G Δ B) (i : Fin 3) (J : ℕ) (hδ : 0 < δ)
    (l : Fin n → Fin 2) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ band n J, |defect G Δ B i h l y| ≤ δ := by
  have hA : IsCompact (({0} : Set (Point 2)) ×ˢ band n J) :=
    isCompact_singleton.prod (band_compact n J)
  have hs := hU n (spin ∘ l) (axis i) (radius_axis i) _ hA (by
    rintro ⟨w, y⟩ ⟨rfl, hy⟩
    exact band_distinct hy)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hs δ hδ] with h hh y hy
  have hd := hh (0, y) ⟨rfl, hy⟩
  rw [Real.dist_eq] at hd
  exact hd.le

theorem splitPair_congr {H : Mixed} {l : Fin n → Label} {h₀ : ℝ} {v c : Point 2} {y : Config 2 n}
    (h₁ : H (n + 2) (Fin.cons (spin 0) (Fin.cons (spin 1) l))
        (Fin.cons (c - h₀ • v) (Fin.cons (c + h₀ • v) y)) =
      G (n + 2) (Fin.cons (spin 0) (Fin.cons (spin 1) l))
        (Fin.cons (c - h₀ • v) (Fin.cons (c + h₀ • v) y)))
    (h₂ : H (n + 2) (Fin.cons (spin 1) (Fin.cons (spin 0) l))
        (Fin.cons (c - h₀ • v) (Fin.cons (c + h₀ • v) y)) =
      G (n + 2) (Fin.cons (spin 1) (Fin.cons (spin 0) l))
        (Fin.cons (c - h₀ • v) (Fin.cons (c + h₀ • v) y))) :
    Multiple.splitPair H Δ B h₀ v c l y = Multiple.splitPair G Δ B h₀ v c l y := by
  simp only [Multiple.splitPair, h₁, h₂]

theorem cons_spin (c : Fin 2) (l : Fin n → Fin 2) :
    (Fin.cons (spin c) (spin ∘ l) : Fin (n + 1) → Label) = spin ∘ (Fin.cons c l) := by
  funext j
  refine Fin.cases rfl (fun _ => rfl) j

/-- The limit of a spin word against the error, without a subsequence. -/
theorem error_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hA : SingleAgrees ν z G) (hG : ExtendsSpin K G) (ha : Vanishing a) (hh : 0 < h₀)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 h₀)) (i : Fin 3) (l : Fin n → Fin 2)
    {y : Config 2 n} (hc : Function.Injective (Fin.cons (0 : Point 2) y))
    (hi : Function.Injective
      (Fin.cons ((0 : Point 2) - h₀ • axis i) (Fin.cons ((0 : Point 2) + h₀ • axis i) y)))
    {s : ℕ → Fin n → Site} (hs : Tendsto (fun k => position (a k) ∘ s k) atTop (𝓝 y)) :
    Tendsto (fun k => insertion ν z (a k) (error ν B i (p k)) (spin ∘ l) 0 (s k)) atTop
      (𝓝 (defect G Δ B i h₀ l y)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, H, hH⟩ := Lattice.Bound.exists_limit hν hS h ht (ha.comp hns)
  have ha' : Vanishing (a ∘ ns ∘ φ) := (ha.comp hns).comp hφ.tendsto_atTop
  have hns' := hns.comp hφ.tendsto_atTop
  have h₀' : Tendsto (fun k => position (a (ns (φ k))) (0 : Site)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k => by funext j; simp [position]
  have hl := error_limit hν hS h hH ha' hh (hp.comp hns') B i hc hi h₀' (hs.comp hns')
    (l := spin ∘ l)
  have hw (c d : Fin 2) : H (n + 2) (Fin.cons (spin c) (Fin.cons (spin d) (spin ∘ l)))
      (Fin.cons ((0 : Point 2) - h₀ • axis i) (Fin.cons ((0 : Point 2) + h₀ • axis i) y)) =
      G (n + 2) (Fin.cons (spin c) (Fin.cons (spin d) (spin ∘ l)))
      (Fin.cons ((0 : Point 2) - h₀ • axis i) (Fin.cons ((0 : Point 2) + h₀ • axis i) y)) := by
    rw [cons_spin, cons_spin, hH.magnetic hν hS h ha' _ hi, hG _ _ _ hi]
  rw [hA _ ha' H hH n i l _ hc, splitPair_congr (hw 0 1) (hw 1 0)] at hl
  exact ⟨φ, hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Permute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Sample

/-!
# Identifying the spin and stress subcollection of a limiting tower

For each finite mixed word it suffices to prescribe its lattice
readings on a countable dense set of separated configurations.
The prescribed readings pass to every further joint extraction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction TopologicalSpace
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule width physical Compatible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ}

namespace Realize

abbrev Letter := Fin 2 ⊕ Fin 3 × Fin 3

def slot (z : Spacing → Spacing) (Δ B : ℝ) (q : ℕ) (r : ℕ+) : Letter → Observable
  | .inl i => fun ξ => (z (mesh q)).val * (ξ 0).val i
  | .inr s => physical Δ B z (mesh q) r (Insertion.pair s)

def sample (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (q : ℕ) (r : ℕ+) (l : Fin m → Letter) (y : Config 2 m) : ℝ :=
  Transfer.productWord ν (slot z Δ B q r ∘ l) (meshSite (q-1) ∘ y)

theorem sample_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B t : ℝ) (q : ℕ) (l : Fin m → Letter) (y : Config 2 m) :
    sample ν z Δ B q (width (t / Real.sqrt 2) (mesh q)) l y =
      Multiple.product ν z Δ B t (q-1) (Sum.map id Insertion.pair ∘ l)
        (meshSite (q-1) ∘ y) := by
  apply integral_congr_ae
  filter_upwards with ξ
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  cases l i with
  | inl a =>
    simp [slot, Multiple.factor, mesh, QFTInfra.LatticeMaximalCorrelation.translate]
  | inr s =>
    simp [slot, Multiple.factor, mesh, symmetricPart_of_symm (Insertion.pair_symm s)]

end Realize

/-- Matching the prescribed kernel on separated dense probes. -/
def Matched (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (n : ℕ → ℕ) (R : ℕ → ℕ+) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Realize.Letter) (i : ℕ), Function.Injective (denseSeq (Config 2 m) i) →
    Tendsto (fun j => Realize.sample ν z Δ B (n j) (R j) l (denseSeq (Config 2 m) i)) atTop
      (𝓝 (Multiple.kernel ν z Δ B m (Sum.map id Insertion.pair ∘ l) (denseSeq (Config 2 m) i)))

theorem Matched.along (hm : Matched ν z Δ B n R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Matched ν z Δ B (n ∘ φ) (R ∘ φ) :=
  fun {_} l i hi => (hm l i hi).comp hφ

theorem schedule_along (hs : Schedule Δ B z (mesh ∘ n) R C)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Schedule Δ B z (mesh ∘ n ∘ φ) (R ∘ φ) C :=
  ⟨hs.positive, hs.large.comp hφ, hs.small.comp hφ, hs.normalized.comp hφ,
    fun L => hφ.eventually (hs.bound L)⟩

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}

theorem Realize.reading_eq (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (j : ℕ) (l : Fin m → Realize.Letter) (y : Config 2 m) :
    PointSource.reading ν Y (Sum.elim σ τ ∘ l) j (meshSite (n j - 1) ∘ y) =
      Realize.sample ν z Δ B (n j) (R j) l y := by
  unfold PointSource.reading Realize.sample
  apply congrArg (fun Z : Fin m → Observable => Transfer.productWord ν Z (meshSite (n j - 1) ∘ y))
  funext i
  simp only [Function.comp_apply]
  cases l i with
  | inl a => exact congrFun (hσ a) j
  | inr s => exact congrFun (hτ s) j

open Multiple.Expansion.Compact (Witness)

/-- Every joint limit of the physical sources on a matched schedule
agrees with the common mixed kernel on its magnetic and stress labels. -/
theorem realize (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hm : Matched ν z Δ B n R) (hj : PointSource.Joint ν Y H)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X) :
    Known H σ τ (Multiple.kernel ν z Δ B) := by
  intro m l y hy
  let G := Multiple.kernel ν z Δ B m (Sum.map id Insertion.pair ∘ l)
  have hg : Witness G G :=
    ⟨fun _ hv => Multiple.kernel_analytic hν hS h ht B m _ hv, fun _ _ => rfl⟩
  have hu : Witness G (H m (Sum.elim σ τ ∘ l)) := by
    refine ⟨fun _ hv => hj.analytic _ hv, ?_⟩
    intro i hi
    let v := denseSeq (Config 2 m) i
    have hx : Tendsto (fun j => position (mesh (n j)) ∘ (meshSite (n j - 1) ∘ v))
        atTop (𝓝 v) := (tendsto_meshConfig v).comp ((tendsto_sub_atTop_nat 1).comp hn)
    have hh := hj.tendsto (Sum.elim σ τ ∘ l) (x := fun j => meshSite (n j - 1) ∘ v) hi hx
    exact tendsto_nhds_unique
      (hh.congr fun j => Realize.reading_eq ν hn hs hσ hτ j l v) (hm l i hi)
  exact hu.unique hg hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end

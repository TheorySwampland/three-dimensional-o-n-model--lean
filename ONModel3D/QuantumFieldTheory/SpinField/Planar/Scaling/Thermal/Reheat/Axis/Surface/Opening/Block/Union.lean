module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Plane

/-! Strong convergence of physical projections on separated thermal
rectangles. No common microscopic law or magnetic unit is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Planar.Recovery
open Strong.Magnetic (info)
open Strong.Mesh (field)
open Strong.Exterior (Cylinder)
open Recovery.Block (Generates)
open Recovery.Block.Unit (Rectangular others)
open Recovery.Block.Union (support contains complete)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {I : Type} [Fintype I] {D : I → Set (Point 2)}
    {t : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (hS : IsRawField S) (h : Reheat.Realization S t a z μ)
    (hd : ∀ i, Rectangular (D i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))

include hS h hd he

theorem error {b : I → ℕ → Cut} (hb : ∀ i, Generates (D i) μ (b i))
    {Y : Field 2 → ℝ} (hY : Cylinder (closure (⋃ i, D i))ᶜ Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Error (fun n => XY.freeState (t n)) S z a (fun n i => location (a n) ⁻¹' D i) b Y := by
  obtain ⟨E,hE,he',hY'⟩ := support hY
  have hs : ∀ i, Disjoint (closure (D i)) (closure E) := by
    rw [hE.isClosed.closure_eq]
    exact fun i => Set.disjoint_left.mpr fun _ hx hz =>
      he' hz (closure_mono (Set.subset_iUnion D i) hx)
  have hr := Recovery.Block.Unit.disjoint_others he hs
  refine Opening.Block.Refresh.sequence (T := fun n i => location (a n) ⁻¹' others D E i)
    (B := fun n => location (a n) ⁻¹' E) hS ?_ ?_ hb ?_
    (fun i => (hd i).gap h.fine (hr i))
    (fun i => Opening.Block.Distance.separated hS h (hd i) (hb i) (hr i))
    hY.continuous.measurable (fun x => (abs_of_nonneg (hy x).1).trans_le (hy x).2)
    (.of_forall fun n => Strong.Magnetic.local_lattice hS (fun _ => z n) (a n) hY')
  · exact .of_forall fun _ i j hj _ hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩)
  · exact .of_forall fun _ _ _ hx => Or.inl hx
  exact fun _ _ hf => .of_forall fun _ => Set.preimage_mono hf.2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = (XY.freeState (t n)).toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S (fun _ => z n) (a n) (π n ξ) f) atTop (fun ξ => G ξ f))

include hp hl hG hg ht

theorem cylinder (Y : Field 2 → ℝ) (hY : Cylinder (closure (⋃ i, D i))ᶜ Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ ξ, (((XY.freeState (t n)).toMeasure[Y ∘ field S (fun _ => z n) (a n) |
      ⨆ i, Cell.information (location (a n) ⁻¹' D i)]) (π n ξ) -
        (μ.toMeasure[Y | info (⋃ i, D i)]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  choose b hb using fun i => Recovery.Block.generates (D i) μ
  exact projection hS h.field.1 hb (contains D a) hp hl hG hg ht hY.continuous hy
    (error hS h hd he hb hY hy)

theorem strong
    {X : Field 2 → ℝ} (hX : MemLp X 2 μ.toMeasure) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 (XY.freeState (t n)).toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, (((XY.freeState (t n)).toMeasure[Z n | ⨆ i, Cell.information (location (a n) ⁻¹' D i)]) (π n ξ) -
      (μ.toMeasure[X | info (⋃ i, D i)]) (G ξ))^2 ∂ρ) atTop (𝓝 0) :=
  Extend.strong hS hp hl hG hg ht (contains D a)
    (cylinder hS h hd he hp hl hG hg ht)
    (complete (Opening.Boundary.evaluate hS h (isOpen_iUnion fun i => (hd i).open_set)
      (Recovery.Block.Union.Boundary.Plane.null hd)) hX) hX hZ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union

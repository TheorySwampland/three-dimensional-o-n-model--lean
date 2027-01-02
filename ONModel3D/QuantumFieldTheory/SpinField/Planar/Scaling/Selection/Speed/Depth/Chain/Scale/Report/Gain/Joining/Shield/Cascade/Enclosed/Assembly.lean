module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Propagate an arbitrary finite family through a single parent annulus. The dyadic ratio and all the child budgets may be selected after the mesh threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Strong
open Stress.Fixed
open Stress.Fixed.Gap.Compact (ApartAt ProductControl)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {ι : Type} [Fintype ι] {x : ι → Point 2} {r R : ι → Spacing}
    {X : ι → Field 2 → ℝ} {u : ι → ℝ} {A : ℝ}

open Shell (mirror)

theorem island_transfer (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {p B : ℝ},
      IsFreeBoundaryState betaChi ν → 0 < p → 0 ≤ B → Shell.Transfers ν p B →
      ∀ {S : LatticeFamily} {a : ℕ → Spacing}, IsRawField S → (z : Spacing → Spacing) →
      Vanishing a → ∀ {ι : Type} [Fintype ι] {x : ι → Point 2} {r R : ι → Spacing}
      {X : ι → Field 2 → ℝ} {c : Point 2} {v V : Spacing} {F : Field 2 → ℝ},
      (∀ i, (r i).val < (R i).val) →
      (∀ i, Exterior.Cylinder {w | Critical.Interaction.radius (w - x i) < (r i).val} (X i)) →
      (∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1) →
      v.val < V.val → Exterior.Cylinder {w | Critical.Interaction.radius (w-c) < v.val} F →
      (∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) →
      (Pairwise fun i j => 30*((R i).val + (R j).val) <
        Critical.Interaction.radius (x i - x j)) →
      (∀ i, Critical.Interaction.radius (x i - c) + 8*(R i).val < V.val) →
      ∀ᶠ k in atTop, ∀ L : ℕ, 2*extent (a k) V ≤ L →
      ∀ t > (0:ℝ), t*extent (a k) V ≤ L →
      ∀ u : ι → ℝ, (∀ i, prediction (island S z (a k) (x i) (X i))
        (extent (a k) (R i)) ≤ u i) →
      ∀ δ : ℝ, mirror ν (island S z (a k) c (F * ∏ i, X i)) (2*extent (a k) V) ≤
        2*δ*(C^Fintype.card ι * ∏ i, u i) →
      prediction (island S z (a k) c (F * ∏ i, X i)) L ≤
        B * (t^(-p) + 2*δ) * (C^Fintype.card ι * ∏ i, u i) := by
  obtain ⟨C,hC,h⟩ := Gap.Compact.enclosed_transfer ht
  refine ⟨C,hC,?_⟩
  intro ν p B hν hp hB hT S a hS z ha ι hι x r R X c v V F hr hx hX hv hf hF hsep hin
  let e := (Fintype.equivFin ι).symm
  have hc := enclosed_children ha (x := x ∘ e) (R := R ∘ e)
    (fun _ _ hij => hsep (e.injective.ne hij)) (fun i => hin (e i))
  filter_upwards [(large ha V).eventually (h hν hp hB hT),hc,island_family hS z ha hr hx hX,
    island_local hS z ha hv hf hF] with k hk h₀ hi h₁ L hL t ht htL u hu δ hm
  rw [← Equiv.prod_comp e X,aggregate S z (a k) c (fun i => x (e i)) F (fun i => X (e i)),
    ← Equiv.prod_comp e u] at hm ⊢
  exact hk L hL t ht htL h₀.1 h₀.2.1 h₀.2.2 (fun i => (hi (e i)).1)
    (fun i => (hi (e i)).2.1) (fun i σ => ((hi (e i)).2.2 σ).1)
    (fun i => u (e i)) (fun i => hu (e i)) _ h₁.1.1 h₁.2.2 h₁.2.1 δ hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end

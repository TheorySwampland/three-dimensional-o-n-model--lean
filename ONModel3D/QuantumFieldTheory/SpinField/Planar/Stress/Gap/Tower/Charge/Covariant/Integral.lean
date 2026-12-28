module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Covariant.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Covariant.Weight

/-!
# Transporting a charge with both point insertions
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

namespace Cubic

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}

variable {ι : Type} {H : PointSource.Collection ι} {Y : ι → PointSource n}
    {τ : Fin 3 × Fin 3 → ι} {ρ : P.carrier → ι} {Δ b C : ℝ} {L : ℕ → ℕ+}

open Shell.Visitor (Schedule)

open Visitor.Global (scaled)


private theorem ordered (g : Motion) (F G : Fin 3 → Fin 3 → ℝ)
    (h : ∀ i j, F i j = G (g.1 i) (g.1 j)) :
    (∑ i, ∑ j, F i j) = ∑ i, ∑ j, G i j := by
  refine Eq.trans ?_ (Equiv.sum_comp g.1 (fun i => ∑ j, G i j))
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_congr rfl fun j _ => h i j).trans (Equiv.sum_comp g.1 (G (g.1 i)))

private theorem cons {α : Type} (a b c : α) :
    (Fin.cons a ![b,c] : Fin 3 → α) = ![a,b,c] := by
  funext i
  fin_cases i <;> rfl

theorem contract (R : Readings P) (S : Symmetry P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (hs : Schedule Δ b z (mesh ∘ n) L C)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress R.growing hs (Insertion.pair t)).X)
    (g : Motion) (x y : P.carrier) {p q : Point 2}
    (ht : Function.Injective (![p,0,q] : Config 2 3)) {A B : Tensor}
    (h : ∀ i j, B i j = factor g i j * A (g.1 i) (g.1 j)) :
    T H τ ![ρ (S.rotate g x),ρ (S.rotate g y)] ![0,g.loc q] B (g.loc p) =
      T H τ ![ρ x,ρ y] ![0,q] A p := by
  have he : g.loc ∘ ![p,0,q] = (![g.loc p,0,g.loc q] : Config 2 3) := by
    funext i
    fin_cases i <;> simp
  unfold T
  simp only [cons]
  refine ordered g _ _ fun i j => ?_
  have hh := entry R S hH hρ hs hτ g i j x y ht
  rw [he] at hh
  rw [h, ← hh]
  ring

theorem transport (R : Readings P) (S : Symmetry P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (hs : Schedule Δ b z (mesh ∘ n) L C)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress R.growing hs (Insertion.pair t)).X)
    (g : Motion) (x y : P.carrier) {q : Point 2} (hq : q ≠ 0)
    {V U : Point 2 → Point 2} (h : ∀ p, g.loc (V p) = U (g.loc p)) (r : ℝ) :
    charge H τ ![ρ (S.rotate g x),ρ (S.rotate g y)] ![0,g.loc q] U (scaled 0 r) =
      charge H τ ![ρ x,ρ y] ![0,q] V (scaled 0 r) := by
  have hy : Function.Injective (![0,q] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr hq.symm
  have hx : ∀ᵐ p : Point 2, ∀ i : Fin 2, p ≠ (![0,q] : Config 2 2) i :=
    ae_all_iff.mpr fun i => Measure.ae_ne volume _
  unfold charge
  refine (integral g _).symm.trans (integral_congr_ae ?_)
  filter_upwards [hx] with p hp
  have ht : Function.Injective (![p,0,q] : Config 2 3) := by
    rw [← cons]
    exact Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => hp i hi.symm,hy⟩
  exact contract R S hH hρ hs hτ g x y ht (fun i j => weight_eq g r p i j h)

end Cubic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end

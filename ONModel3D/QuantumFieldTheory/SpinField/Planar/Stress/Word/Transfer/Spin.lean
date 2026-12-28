module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic

/-! Uniform analytic disks for pure magnetic words from their separated point limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {K : Kernel 2} {m : ℕ} {a : ℕ → Spacing}

theorem magnetic_bound (h : HasSpinKernelLimit ν z K m) (ha : Vanishing a)
    (l : Fin m → Fin 2) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∀ y : Fin m → Site,
      Enclosed C ρ (position (a k) ∘ y) →
      |(z (a k)).val ^ m * spinMoment ν l y| ≤ M := by
  exact productBound_of_limit (a := a) (f := K m l)
    (F := fun k y => (z (a k)).val ^ m * spinMoment ν l y)
    (fun {u} hu x y hi hx => h l y hi (a ∘ u) (ha.comp hu) x hx) C ρ hC hρ

/-- Spin components in a common magnetic field unit. -/
def magnetic (z : Spacing → Spacing) (b : Spacing) (l : Fin m → Fin 2) :
    Fin m → Observable := fun i σ => (z b).val * (σ 0).val (l i)

theorem productWord_magnetic (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (b : Spacing) (l : Fin m → Fin 2) (x : Fin m → Site) :
    productWord ν (magnetic z b l) x = (z b).val ^ m * spinMoment ν l x := by
  unfold productWord spinMoment
  rw [← integral_const_mul]
  simp only [magnetic, QFTInfra.LatticeMaximalCorrelation.translate, add_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem double_magnetic (n : Normal) (z : Spacing → Spacing) (b : Spacing)
    (l : Fin m → Fin 2) (S : Finset (Fin m)) :
    pack (doubledReading n (magnetic z b l) S) =
      magnetic z b (pack (Sum.elim (fun i : S => l i) (fun i : S => l i))) := by
  funext i σ
  dsimp only [pack, Function.comp_apply, magnetic, doubledReading]
  cases (Fintype.equivFin (S ⊕ S)).symm i <;> simp [Normal.reflect, magnetic]

theorem magnetic_squareBound (h : ∀ n, HasSpinKernelLimit ν z K n)
    (ha : Vanishing a) (l : Fin m → Fin 2) :
    SquareBound ν a (fun k => magnetic z (a k) l) := by
  intro C ρ hC hρ S
  obtain ⟨M, hM, hb⟩ := magnetic_bound (h _) ha
    (pack (Sum.elim (fun i : S => l i) (fun i : S => l i))) hC hρ
  refine ⟨M, hM, ?_⟩
  filter_upwards [hb] with k hk y hy n
  rw [double_magnetic, productWord_magnetic]
  exact (le_abs_self _).trans (hk y hy)

theorem magnetic_cutFamily (hν : IsReflectionPositiveState ν.toMeasure)
    (h : ∀ n, HasSpinKernelLimit ν z K n) (ha : Vanishing a) (l : Fin m → Fin 2) :
    Chart.CutFamily a (fun k x => (z (a k)).val ^ m * spinMoment ν l x) := by
  have hb (k : ℕ) (i : Fin m) : IsBoundedObservable (magnetic z (a k) l i) :=
    (coordinate_bounded 0 (l i)).smul (z (a k)).val
  have hs (k : ℕ) (i : Fin m) : DependsOn (magnetic z (a k) l i) (box 0 : Set Site) := by
    intro σ τ he
    simp only [magnetic, he 0 (mem_box_norm.mpr (by simp))]
  have ht := (magnetic_squareBound h ha l).cutFamily hν ha hb (r := fun _ => 0)
    (by simp) hs
  have he (k : ℕ) : productWord ν (magnetic z (a k) l) =
      fun x => (z (a k)).val ^ m * spinMoment ν l x :=
    funext (productWord_magnetic ν z (a k) l)
  simpa only [he] using ht

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry

/-! The frozen test leaves a radial magnetic window at the stress center.
It has the same cubic symmetries at every site, including the bottom
ball where the magnetic and stress sites can coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open OrderedPhase.Wall (signedPermutation_bijective signedPermutation_stable)

namespace ContactGrid

variable {j r : ℕ} {b : Spacing} {bottom : Bool} {x : Site}
    {X : Observable} {z : Spacing → Spacing}

def nearRadius (b : Spacing) (j : ℕ) : ℕ := ⌈2 * shellSize j / b.val⌉₊

def radialWeight (b : Spacing) (j : ℕ) (bottom : Bool) (y : Site) : ℝ :=
  shellCut j bottom (-position b y)

def radialWindow (z : Spacing → Spacing) (b : Spacing) (j : ℕ) (bottom : Bool) (i : Fin 2) :
    Observable := window z b i (box (nearRadius b j)) (radialWeight b j bottom)

theorem radialWeight_bound (b : Spacing) (j : ℕ) (bottom : Bool) (y : Site) :
    |radialWeight b j bottom y| ≤ 1 := by
  have h := shellCut_mem_Icc j bottom (-position b y)
  exact (abs_of_nonneg h.1).trans_le h.2

theorem radialWeight_clear {y : Site} (hy : radialWeight b j false y ≠ 0) :
    shellSize j / 4 < b.val * ‖y‖ := by
  have hh : legCut j false (0 : Fin 1) 0 (position b 0 - position b y) ≠ 0 := by
    have h₀ : position b 0 = 0 := by funext i; simp [position]
    simpa [legCut, h₀, radialWeight] using hy
  simpa only [sub_zero] using clear_site hh

theorem radialWindow_bounded (z : Spacing → Spacing) (b : Spacing) (j : ℕ)
    (bottom : Bool) (i : Fin 2) : IsBoundedObservable (radialWindow z b j bottom i) :=
  .of_continuous (window_continuous _ _ _ _ _)

theorem radialWindow_dependsOn (hr : nearRadius b j ≤ r) (i : Fin 2) :
    DependsOn (radialWindow z b j bottom i) (box r : Set Site) := by
  apply dependsOn_box_mono hr
  intro σ τ h
  exact Finset.sum_congr rfl fun y hy => by rw [h y hy]

theorem radialWeight_invariant (b : Spacing) (j : ℕ) (bottom : Bool) (y : Site)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    radialWeight b j bottom (signedPermutation π (direction ∘ s) y) =
      radialWeight b j bottom y := by
  have hr : radius (-position b (signedPermutation π (direction ∘ s) y)) =
      radius (-position b y) := by
    unfold radius
    congr 1
    refine (Finset.sum_congr rfl (g := fun i : Fin 3 =>
      (-position b y) (π i) ^ 2) ?_).trans
      (Equiv.sum_comp π (fun i => (-position b y) i ^ 2))
    intro i _
    cases h : s i <;> simp [signedPermutation, position, h, direction]
  simp only [radialWeight, shellCut, innerCut, radialCut, hr]

theorem radialWindow_invariant (z : Spacing → Spacing) (b : Spacing)
    (j : ℕ) (bottom : Bool) (i : Fin 2) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (σ : SpinConfiguration 2) :
    radialWindow z b j bottom i (σ ∘ signedPermutation π (direction ∘ s)) =
      radialWindow z b j bottom i σ := by
  let θ := signedPermutation π (direction ∘ s)
  have he : ∀ t, (direction ∘ s) t = 1 ∨ (direction ∘ s) t = -1 := by
    intro t
    cases h : s t <;> simp [direction, h]
  have hi : Function.Bijective θ := signedPermutation_bijective π _ he
  have hs := signedPermutation_stable π _ he (nearRadius b j)
  unfold radialWindow window
  refine Finset.sum_bij (fun y _ => θ y) (fun y hy => (hs y).mpr hy)
    (fun _ _ _ _ h => hi.injective h) ?_ ?_
  · intro y hy
    obtain ⟨t, rfl⟩ := hi.surjective y
    exact ⟨t, (hs t).mp hy, rfl⟩
  · intro y _
    simp only [θ, Function.comp_apply, radialWeight_invariant]

theorem radialWindow_parity (X : Observable) (z : Spacing → Spacing) (b : Spacing)
    (j : ℕ) (bottom : Bool) (i : Fin 2) (c : ℝ) :
    PreservesParity X (c • (X * radialWindow z b j bottom i)) := by
  intro π s δ _ h σ
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, radialWindow_invariant, h]
  ring

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Width

/-! # One comparison on a prescribed wall

An intermediate reading at twice the radius gives the same estimate
for a full doubling and for the shorter final step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete.Change
open scoped Topology

variable {ν : Grid.Law} {k n L : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H p α κ ρ t v ε δ G T τ : ℝ}

theorem bridge {U : Network} (hn : 0 < n) (ht : 0 < t)
    (htv : t ≤ v) (hv : v ≤ 1) (hv' : v ≤ 2*t)
    (hT : 1 ≤ T) (hl : (L:ℝ) ≤ T*(2*n:ℕ)) (hu : ((2*n:ℕ):ℝ) ≤ T*L)
    (hsmall : T*t^δ ≤ τ)
    (h : ∀ g : ℕ → ℝ, Adjacent g n (2*n) → g (2*n) = t → Nearby U g A δ G τ n (2*n)) :
    total (atWidth U A (2*n) t - atWidth U A n v) L ≤ G * T^27 * t^δ := by
  let f : ℕ → ℝ := fun j => if j = n then v else t
  have hf : f n = v := ite_eq_left rfl
  have hg : f (2*n) = t := ite_eq_right (by omega)
  have ha : Adjacent f n (2*n) :=
    ⟨hn,by omega,le_rfl,hg.symm ▸ ht,hf.symm ▸ hv,by rwa [hf,hg],by rwa [hf,hg]⟩
  have he := h f ha hg L T hT hl hu (by rwa [hg])
  rwa [reading_width,reading_width,hf,hg] at he

theorem step (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hn : 0 < n)
    (ht : 0 < t) (htv : t ≤ v) (hv : v ≤ 1) (hv' : v ≤ 2*t) (hℓ : 4 ≤ n*t)
    (hT : 1 ≤ T) (hl : (L:ℝ) ≤ T*(2*n:ℕ)) (hu : ((2*n:ℕ):ℝ) ≤ T*L)
    (hsmall : T*t^δ ≤ τ)
    (h : ∀ g : ℕ → ℝ, Adjacent g n (2*n) → g (2*n) = t →
      Nearby (Net.reading W ν Y k) g A δ G τ n (2*n)) :
    let f := atWidth (Net.reading W ν Y k) A n
    total (f t - f v) L ≤ 2 * G * T^27 * t^δ := by
  let U := Net.reading W ν Y k
  have h₁ := width_data hν W Y hk hA ht (htv.trans hv) hℓ
  have h₂ := width_data hν W Y hk hA (ht.trans_le htv) hv
    (hℓ.trans (mul_le_mul_of_nonneg_left htv (Nat.cast_nonneg _)))
  have h₃ := width_data hν W Y hk hA ht (htv.trans hv)
    (hℓ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : n ≤ 2*n)) ht.le))
  refine (h₁.total_chain h₃ h₂ L).trans ?_
  rw [total_comm (atWidth U A n t)]
  exact (add_le_add
    (bridge hn ht le_rfl (htv.trans hv) (htv.trans hv') hT hl hu hsmall h)
    (bridge hn ht htv hv hv' hT hl hu hsmall h)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Uniform

/-! # Change the mesh fraction on a fixed wall in two adjacent steps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress.Fixed.Construction.Mesh.Grid
open Stress.Fixed.Construction.Mesh renaming sample → measured
open scoped Topology

/-- Fix the outer radius, but allow the fraction of cells sampled by
one report to vary. The depth is always recomputed at that fraction. -/
def atWidth (U : Network) (A : ℝ) (n : ℕ) (t : ℝ) : Raw :=
  reading U (fun _ => t) A n

theorem reading_width (U : Network) (A : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    reading U g A n = atWidth U A n (g n) := rfl

variable {ν : Law} {U : Network} {g : ℕ → ℝ} {A C B t u δ τ G : ℝ}
    {k n : ℕ}

theorem width_data (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (ht : 0 < t) (ht' : t ≤ 1) (hℓ : 4 ≤ n*t) :
    TensorData (atWidth (Net.reading W ν Y k) A n t) :=
  reading_data (g := fun _ => t) hν W Y hk hℓ (depth_one hA ht ht')

theorem double_step (hn : 0 < n) (ht : 0 < t) (htu : t ≤ u) (hu : u ≤ 1) (hu' : u ≤ 2*t)
    (hsmall : 2 * t^δ ≤ τ)
    (h : ∀ g : ℕ → ℝ, Adjacent g n (2*n) → g (2*n) = t → Nearby U g A δ G τ n (2*n)) :
    total (atWidth U A (2*n) t - atWidth U A n u) n ≤ G * 2^27 * t^δ := by
  let f : ℕ → ℝ := fun j => if j = n then u else t
  have hf : f n = u := ite_eq_left rfl
  have hg : f (2*n) = t := ite_eq_right (by omega)
  have ha : Adjacent f n (2*n) := by
    exact ⟨hn,by omega,le_rfl,hg.symm ▸ ht,hf.symm ▸ hu,by rwa [hf,hg],by rwa [hf,hg]⟩
  have h₁ : (n:ℝ) ≤ 2 * ((2*n:ℕ):ℝ) := by push_cast; linarith
  have h₂ : ((2*n:ℕ):ℝ) ≤ 2 * (n:ℝ) := by push_cast; exact le_rfl
  have he := h f ha hg n 2 one_le_two h₁ h₂ (by rwa [hg])
  rwa [reading_width,reading_width,hf,hg] at he

theorem double (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hn : 0 < n) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (hℓ : 4 ≤ n*t) (hsmall : 2*t^δ ≤ τ)
    (h : ∀ g : ℕ → ℝ, Adjacent g n (2*n) → g (2*n) = t →
      Nearby (Net.reading W ν Y k) g A δ G τ n (2*n)) :
    let U := Net.reading W ν Y k
    total (atWidth U A n t - atWidth U A n (2*t)) n ≤ 2 * G * 2^27 * t^δ := by
  let U := Net.reading W ν Y k
  have hle : t ≤ 2*t := by linarith only [ht]
  have h₁ := width_data hν W Y hk hA ht (hle.trans ht') hℓ
  have h₂ := width_data hν W Y hk hA (by positivity : 0 < 2*t) ht'
    (hℓ.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)))
  have h₃ := width_data hν W Y hk hA ht (hle.trans ht')
    (hℓ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : n ≤ 2*n)) ht.le))
  refine (h₁.total_chain h₃ h₂ n).trans ?_
  rw [total_comm (atWidth U A n t)]
  exact (add_le_add (double_step hn ht le_rfl (hle.trans ht') hle hsmall h)
    (double_step hn ht hle ht' le_rfl hsmall h)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end

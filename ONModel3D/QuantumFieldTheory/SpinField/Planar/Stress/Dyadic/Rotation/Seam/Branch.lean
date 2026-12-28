module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Constants

/-! # Angular charts with a common lattice reference -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Filter Harmonic

/-- A local interpolation on a complex coordinate disk matching one
angular value and the common lattice reference. -/
def Fits {ι : Type} (N R : ℝ) (x : ι → ℝ) (Y : (ι → ℤ) → ℂ) (v : ℂ) : Prop :=
  ∃ g : (ι → ℂ) → ℂ, Differentiable ℂ g ∧
    g (fun i => (x i:ℂ)) = v ∧
    (∀ z, (∀ i, ‖z i - (x i:ℂ)‖ ≤ R^(-(1/5:ℝ))) → ‖g z‖ ≤ R^(N^2:ℝ)/2) ∧
    ∀ p : ι → ℤ, (∀ i, |(p i:ℝ) / R - x i| ≤ R^(-(1/5:ℝ))) →
      ‖g (fun i => (p i:ℂ)/R) - Y p‖ ≤ Real.exp (-(R^(1/2:ℝ)))/2

/-- All representatives of the same real angle share a lattice reference. -/
structure Branch (C N R : ℝ) {ι : Type} [Fintype ι] (X : ℝ → ι → ℝ)
    (Y : (ι → ℤ) → ℂ) (x : ℝ) (F : ℂ → ℂ) : Prop where
  holo : Differentiable ℂ F
  bound : ∀ t : ℝ, |t-x| ≤ 2*(N^121)⁻¹ → ∀ b : ℝ, |b| ≤ 4*N^16 →
    ‖F (coord t b)‖ ≤ Real.exp (C*N^17)
  interpolate : ∀ t : ℝ, ∀ k : ℤ, |t+k*period-x| ≤ 2*(N^121)⁻¹ →
    Fits N R (X t) Y (F ((t+k*period:ℝ):ℂ))

structure Ready (C N R : ℝ) : Prop where
  large : 2000 ≤ N
  lower : Real.exp (N^200) ≤ R
  pair : Pair C N R
  real : ∀ {ι : Type} [Fintype ι], (Fintype.card ι : ℝ) ≤ 6*N →
    ∀ {X : ℝ → ι → ℝ} {Y : (ι → ℤ) → ℂ} {x y : ℝ} {F G : ℂ → ℂ},
      Branch C N R X Y x F → Branch C N R X Y y G →
      ∀ t : ℝ, ∀ k : ℤ, |t-x| ≤ 2*(N^121)⁻¹ → |t+k*period-y| ≤ 2*(N^121)⁻¹ →
        ‖F t - G ((t+k*period:ℝ):ℂ)‖ ≤ Real.exp (-(R^(3/10:ℝ)))

theorem ready (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, Real.exp (N^200) ≤ R → Ready C N R := by
  filter_upwards [eventually_ge_atTop (2000:ℝ), pair C hc, interpolation] with N hn hp hi
  intro R hr
  refine ⟨hn,hr,hp R hr,?_⟩
  intro ι _ hd X Y x y F G hF hG t k ht ht'
  obtain ⟨f,hf,he,hb,hg⟩ := hF.interpolate t 0 (by simpa using ht)
  rw [Int.cast_zero, zero_mul, add_zero] at he
  obtain ⟨g,hg',he',hb',hg₂⟩ := hG.interpolate t k ht'
  rw [← he, ← he']
  refine hi R hr hd (X t) (fun z => f z - g z) (hf.sub hg') ?_ ?_
  · intro z hz
    exact (norm_sub_le _ _).trans ((add_le_add (hb _ hz) (hb' _ hz)).trans_eq (add_halves _))
  intro p hp'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Y p) _).trans (by
    rw [norm_sub_rev (Y p)]
    exact (add_le_add (hg _ hp') (hg₂ _ hp')).trans_eq (add_halves _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end

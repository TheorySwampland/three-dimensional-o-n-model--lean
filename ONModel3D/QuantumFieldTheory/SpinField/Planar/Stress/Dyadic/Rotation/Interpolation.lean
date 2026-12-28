module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Interpolation.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Interpolation.Lattice

/-!
# Comparing real-angle charts from their lattice values

At each real centre, translate the polydisk to the origin and use
consecutive lattice nodes starting with the floor of each scaled
coordinate. The product norm and the sum of the coordinate errors
are both absorbed by the lattice accuracy and the Taylor remainders.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter

theorem interpolation :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, Real.exp (N^200) ≤ R →
      ∀ {ι : Type} [Fintype ι], (Fintype.card ι : ℝ) ≤ 6*N →
        ∀ (x : ι → ℝ) (F : (ι → ℂ) → ℂ), Differentiable ℂ F →
        (∀ z, (∀ i, ‖z i - (x i : ℂ)‖ ≤ R^(-(1/5:ℝ))) → ‖F z‖ ≤ R^(N^2:ℝ)) →
        (∀ p : ι → ℤ, (∀ i, |(p i:ℝ) / R - x i| ≤ R^(-(1/5:ℝ))) →
          ‖F (fun i => (p i:ℂ) / R)‖ ≤ Real.exp (-(R^(1/2:ℝ)))) →
          ‖F (fun i => (x i:ℂ))‖ ≤ Real.exp (-(R^(3/10:ℝ))) := by
  filter_upwards [eventually_ge_atTop (1000:ℝ)] with N hn
  intro R hr ι _ hd x F hf hb hg
  have hr₀ := (Real.exp_pos _).trans_le hr
  obtain ⟨ht,hq,hs,hts⟩ := Interpolation.radius_bounds hn hr
  exact (Interpolation.sample hr₀ (Interpolation.order_pos hn hr) ht ht.le hq
    (by positivity) (Real.exp_pos _).le hs hts x F hf hb hg).trans
      (Interpolation.expense hn hr hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end

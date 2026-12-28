module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Damage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost

/-! Restricting the clock to a subwindow costs only the two
sampling multiplicities. Full field removal adds the product of
the two pointwise magnetization caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian NonGaussian.Bridge

namespace Loss

variable {I E α : Type} [Fintype I] [Fintype E] (G : Bridge.Graph I E)
    {q u r : I → ℝ} {b : I} {f : ℝ} {T D : Finset α} (P : α → I)

theorem restrict (hr : r ≤ q) (hD : D ⊆ T) :
    damage G q D P r ≤ damage G q T P r := by
  have hn (i j : α) : 0 ≤ response G q (P i) (P j) - response G r (P i) (P j) :=
    sub_nonneg.mpr (response_mono G hr _ _)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hD
    (fun j _ _ => hn i j)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hD
    (fun i _ _ => Finset.sum_nonneg fun j _ => hn i j)

variable [DecidableEq I]

theorem remove (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : ∀ i, i ≠ b → u i = 1)
    (hb : 0 < q b) (hr : 0 ≤ r) (hR : r ≤ q) (he : r b = q b) (hD : D ⊆ T)
    (hf : ∀ i ∈ D, response G q (P i) b ≤ f) :
    damage G (u*q) D P (u*r) ≤ damage G q T P r + (D.card:ℝ)^2 * (f^2 / q b) := by
  refine le_trans ?_ (add_le_add (restrict G P hR hD) (le_refl _))
  have h := Finset.sum_le_sum (s := D) fun i hi => Finset.sum_le_sum (s := D) fun j hj =>
    point G hq hu hu' ht hb hr hR he (P i) (P j) (hf i hi) (hf j hj)
  simpa only [damage, Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,sq (D.card:ℝ),
    mul_assoc] using h

theorem mean_remove (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : ∀ i, i ≠ b → u i = 1)
    (hb : 0 < q b) (hr : 0 ≤ r) (hR : r ≤ q) (he : r b = q b) (hD : D ⊆ T)
    (hf : ∀ i ∈ D, response G q (P i) b ≤ f)
    {Z : ℝ} (hd : damage G q T P r ≤ (D.card:ℝ)^2 * Z) (hn : 0 < (D.card:ℝ)) :
    damage G (u*q) D P (u*r) / (D.card:ℝ)^2 ≤ Z + f^2 / q b := by
  rw [div_le_iff₀' (by positivity),mul_add]
  exact (remove G P hq hu hu' ht hb hr hR he hD hf).trans (add_le_add hd le_rfl)

end Loss
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Translation.Geometry

/-!
# The radial translation flux on the fixed annulus

A change of variables contributes the cube of the cutoff width. One
power is spent on the derivative of the radial cutoff. Recentring and
dilation then leave the same dimension as the magnetic derivative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.RadialBridge

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress.Geometry
open Critical.Interaction hiding radius
open Insertion.Radial (Good inv_injective inv_ne inv_radius inv_twice dilate_spin reindex spin through)
open scoped Topology ContDiff


variable {n j : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {y : Config 2 n}
    {v : Point 2} {t : ℝ}

theorem scale_stress (hg : G.IsConformal (fun _ => Δ)) (ht : 0 < t)
    (l : Fin n → Fin 2) (hd : Function.Injective (Fin.cons v y)) (A : Tensor) :
    singleStress G A l (t • y) (t • v) =
      t ^ (-(3 + n * Δ)) * singleStress G A l y v := by
  let L : Fin (n + 1) → Fin 2 ⊕ Tensor := Fin.cons (.inr A) (.inl ∘ l)
  have he := (hg.primary _ L _ hd).1 1 0 t (by simp) ht
  have hl : ScalarStressKernel.transform 1 ∘ L = L := by
    funext i
    cases i using Fin.cases <;> simp [L, ScalarStressKernel.transform]
  have hsum : (∑ i, ScalarStressKernel.dimension (fun _ => Δ) (L i)) = 3 + n * Δ := by
    simp [L, Fin.sum_univ_succ, ScalarStressKernel.dimension]
    ring
  have hv : (fun i => t • (Fin.cons v y : Config 2 (n + 1)) i) =
      Fin.cons (t • v) (t • y) :=
    Fin.comp_cons (fun x => t • x) v y
  simp only [hl, hsum, Matrix.one_mulVec, add_zero, hv] at he
  exact he

def density (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (b : Fin 3) (j : ℕ) (y : Config 2 n) (u : Point 2) : ℝ :=
  ∑ a : Fin 3, width j ^ 2 * entry G l y a b (y i + width j • u) * unitPartial a u

theorem flux_integral (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (b : Fin 3) (j : ℕ) (y : Config 2 n) :
    translation G l i b j y = -(∫ u, density G l i b j y u) := by
  rw [translation, mode, integral_scale_shift _ (y i) (width_pos j)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mul_one, traction, density, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← gate_scaled j (y i) u a]
  ring

private theorem scale_weight (ht : 0 < t) (r d : ℝ) :
    t * ((t * r) ^ 2 * t ^ (-(3 + d))) = t ^ (-d) * r ^ 2 := by
  have he : t ^ (3 : ℕ) * t ^ (-(3 + d)) = t ^ (-d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    congr 1
    norm_num
  rw [← he]
  ring

theorem density_scale (hg : G.IsConformal (fun _ => Δ)) {z : Config 2 (n + 1)}
    (hy : Apart j z) (l : Fin (n + 1) → Fin 2) (i : Fin (n + 1)) (b : Fin 3)
    (u : Point 2) :
    magnify j * density G (Fin.cons (l i) (remove i l)) 0 b 4 (Fin.cons 0 (exterior j i z)) u =
      magnify j ^ (-((n + 1 : ℕ) : ℝ) * Δ) * density G l i b (j + 4) z u := by
  rw [density, density, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : unitPartial a u = 0
  · simp only [ha, mul_zero]
  let k := j + 4
  have hpartial := gate_scaled k (z i) u a
  have hm : z i + width k • u ∈ tsupport (fderiv ℝ (gate k (z i))) := by
    by_contra h
    simp only [image_eq_zero_of_notMem_tsupport h, zero_apply, mul_zero] at hpartial
    exact ha hpartial.symm
  have hd := (hy.mono (show j ≤ k from Nat.le_add_right _ _)).distinct i hm
  let A : Tensor := Matrix.single a b 1
  let l' := Fin.cons (α := fun _ : Fin (n + 1) => Fin 2) (l i) (remove i l)
  have he := scale_stress hg (magnify_pos j) l' (distinct_center hd) A
  have hx : magnify j • (Fin.cons 0 (recenter i z) : Config 2 (n + 1)) =
      Fin.cons 0 (exterior j i z) := by
    funext m
    cases m using Fin.cases <;> simp [exterior]
  rw [hx, smul_smul, magnify_width, ← recenter_stress hg l i hd A] at he
  rw [Fin.cons_zero, zero_add]
  change magnify j * (width 4 ^ 2 * singleStress G A l' (Fin.cons 0 (exterior j i z))
      (width 4 • u) * unitPartial a u) =
    magnify j ^ (-((n + 1 : ℕ) : ℝ) * Δ) * (width k ^ 2 *
      singleStress G A l z (z i + width k • u) * unitPartial a u)
  rw [he, ← magnify_width j, neg_mul]
  have hc := scale_weight (magnify_pos j) (width k) (((n + 1 : ℕ) : ℝ) * Δ)
  simp only [k, ← mul_assoc] at hc ⊢
  rw [hc]

theorem translation_scale (hg : G.IsConformal (fun _ => Δ)) {z : Config 2 (n + 1)}
    (hy : Apart j z) (l : Fin (n + 1) → Fin 2) (i : Fin (n + 1)) (b : Fin 3) :
    magnify j * translation G (Fin.cons (l i) (remove i l)) 0 b 4 (Fin.cons 0 (exterior j i z)) =
      magnify j ^ (-((n + 1 : ℕ) : ℝ) * Δ) * translation G l i b j z := by
  rw [translation_eq hg hy (Nat.le_add_right j 4) l i b, flux_integral, flux_integral,
    mul_neg, mul_neg, ← integral_const_mul, ← integral_const_mul]
  exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall (density_scale hg hy l i b)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.RadialBridge
end

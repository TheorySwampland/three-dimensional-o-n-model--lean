module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Mass

/-!
# Redistribution of arbitrary signed lattice weights

Send each weight to the normalized samples of its assigned window.
Both the coefficients of the windows and the new site weights are
bounded independently of their number and radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Cover

open Critical QFTInfra.Foundation
open scoped Classical

variable {ι : Type} {r C : ℝ} {a : Spacing} {V : Finset Site} {w : Site → ℝ}
    (T : Cover ι r)

def label (a : Spacing) (x : Site) : ι := T.tag (location a x)

def transfer (a : Spacing) (x y : Site) : ℝ :=
  T.sample a (T.label a x) y / T.mass a (T.label a x)

def coefficient (a : Spacing) (V : Finset Site) (w : Site → ℝ) (i : ι) : ℝ :=
  (∑ x ∈ V with T.label a x = i, w x) / T.mass a i

def expand [Fintype ι] (a : Spacing) (b : ι → ℝ) (y : Site) : ℝ :=
  ∑ i, b i * T.sample a i y

theorem transfer_nonneg (ha : a.val ≤ r/4) (x y : Site) :
    0 ≤ T.transfer a x y :=
  div_nonneg (T.sample_mem _ _).1 (T.mass_pos ha _).le

theorem transfer_total (ha : a.val ≤ r/4) (x : Site) :
    ∑ y ∈ board a, T.transfer a x y = 1 := by
  unfold transfer
  rw [← Finset.sum_div]
  exact div_self (T.mass_pos ha _).ne'

theorem transfer_close {x y : Site} (hx : location a x ∈ cube)
    (hy : T.transfer a x y ≠ 0) : dist (location a x) (location a y) ≤ 4*r := by
  apply T.close hx
  intro h
  exact hy (by rw [transfer,sample,label,h,zero_div])

theorem coefficient_bound (ha : a.val ≤ r/4) (hC : 0 < C)
    (hV : (↑V : Set Site) ⊆ location a ⁻¹' cube) (hw : ∀ x ∈ V, |w x| ≤ C)
    (i : ι) : |T.coefficient a V w i| ≤ 1000000 * C := by
  let D := V.filter (fun x => T.label a x = i)
  have hn (x) (hx : x ∈ D) : dist (location a x) (T.point i) ≤ 3*r := by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hx
    rw [← h']
    exact T.near _ (hV h)
  have hr := T.positive
  have hD := cluster_card ha D (fun x hx y hy => by
    linarith only [hr, hn x hx, hn y hy, dist_triangle_right (location a x)
      (location a y) (T.point i)])
  rw [coefficient, abs_div, abs_of_pos (T.mass_pos ha i), div_le_iff₀ (T.mass_pos ha i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul D _ C (fun x hx => hw x (Finset.mem_filter.mp hx).1)).trans ?_
  rw [nsmul_eq_mul,mul_right_comm (1000000 : ℝ) C]
  exact mul_le_mul_of_nonneg_right (hD.trans
    (mul_le_mul_of_nonneg_left (T.mass_lower ha i) (by norm_num))) hC.le

variable [Fintype ι]

theorem expand_coefficient (a : Spacing) (V : Finset Site) (w : Site → ℝ) (y : Site) :
    T.expand a (T.coefficient a V w) y = ∑ x ∈ V, w x * T.transfer a x y := by
  rw [expand,← Finset.sum_fiberwise_of_maps_to (g := T.label a)
    (fun _ _ => Finset.mem_univ _) (fun x => w x * T.transfer a x y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coefficient,Finset.sum_div,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by
    rw [transfer,(Finset.mem_filter.mp hx).2]
    ring

theorem expand_bound (ha : a.val ≤ r/4) (hC : 0 < C)
    (hV : (↑V : Set Site) ⊆ location a ⁻¹' cube) (hw : ∀ x ∈ V, |w x| ≤ C)
    (y : Site) : |T.expand a (T.coefficient a V w) y| ≤ 1000000 * C := by
  let D := V.filter (fun x => T.transfer a x y ≠ 0)
  have hn (x) (hx : x ∈ D) : dist (location a x) (location a y) ≤ 4*r := by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hx
    exact T.transfer_close (hV h) h'
  have hD := cluster_card ha D (fun x hx u hu => by
    linarith only [hn x hx,hn u hu,dist_triangle_right (location a x)
      (location a u) (location a y)])
  have hv := volume_pos a T.positive
  have he (x) (hx : x ∈ D) : |w x * T.transfer a x y| ≤ C / volume a r := by
    rw [abs_mul,abs_of_nonneg (T.transfer_nonneg ha _ _),transfer,← mul_div_assoc]
    exact div_le_div₀ (by positivity)
      ((mul_le_mul (hw x (Finset.mem_filter.mp hx).1) (T.sample_mem _ _).2
        (T.sample_mem _ _).1 hC.le).trans_eq (mul_one C)) hv (T.mass_lower ha _)
  rw [expand_coefficient,← Finset.sum_subset (show D ⊆ V from Finset.filter_subset _ _)
    (fun x hx hn => mul_eq_zero_of_right _ (by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hx,h⟩)))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul D _ _ he).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ C / volume a r)).trans_eq
    (by rw [mul_assoc,mul_div_cancel₀ _ hv.ne'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Cover
end

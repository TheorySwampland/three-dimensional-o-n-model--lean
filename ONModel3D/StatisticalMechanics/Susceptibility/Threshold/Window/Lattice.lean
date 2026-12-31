module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Pair
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Sample

/-! A simultaneous translation of the two magnetic factors is a
translation of their weights in the opposite direction. The larger
summation cube includes the displaced support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window

open QuantumFieldTheory.SpinField Critical Planar.Scaling Thermal Synchronous
open Bond.Single.Germ (sample_spread spread link_read supportPair sites mem_sites price legWeight)
open Planar.Stress.Fixed.Construction.Displacement (add_mem step_mem)
open Planar.Stress.Fixed.Construction.Displacement renaming step → axisStep
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Response.Window (side)

variable {S : LatticeFamily} {H : Infrared.Dipole} {d s : ℕ} {u : Site}

def Fits (H : Infrared.Dipole) (d : ℕ) : Prop :=
  ∀ x, (d:ℝ) < ‖x‖ → H.1 x = 0 ∧ H.2 x = 0

theorem fits (hH : H.Admissible) : ∃ d, Fits H d := by
  obtain ⟨L, hL⟩ := hH.1.1.isCompact.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := hH.2.1.isCompact.isBounded.exists_norm_le
  obtain ⟨d, hd⟩ := exists_nat_gt (max L R)
  refine ⟨d, fun x hx => ⟨?_, ?_⟩⟩
  · by_contra he
    exact (hd.trans hx).not_ge ((hL _ (subset_tsupport _ he)).trans (le_max_left _ _))
  · by_contra he
    exact (hd.trans hx).not_ge ((hR _ (subset_tsupport _ he)).trans (le_max_right _ _))

theorem fits_one (hH : H.Inside) : Fits H 1 :=
  fun x hx => hH x ((by norm_num : (1:ℝ)/16 < (1:ℕ)).trans hx)

private def move (u : Site) (t : Site × Site) := (u+t.1, u+t.2)

private theorem cancel (u : Site) (t : Site × Site) : move (-u) (move u t) = t := by
  simp [move]

private theorem moved (hH : H.Admissible) (hd : Fits H d) (hs : 0 < s) (hu : u ∈ box 1) :
    (supportPair (reciprocal s hs) hH).image (move u) ⊆
      box (side d s) ×ˢ box (side d s) := by
  have ht (x : Site) (hx : ¬ (H.1 (latticePoint (reciprocal s hs).val x) = 0 ∧
      H.2 (latticePoint (reciprocal s hs).val x) = 0)) : u+x ∈ box (side d s) := by
    have hb := le_of_not_gt (mt (hd _) hx)
    rw [norm_sample_site, reciprocal, inv_mul_le_iff₀ (Nat.cast_pos.mpr hs)] at hb
    rw [side, Nat.add_mul, one_mul, Nat.add_comm]
    refine add_mem (Cut.box_subset hs hu) (mem_box_norm.mpr ?_)
    rwa [Nat.cast_mul, mul_comm]
  intro z hz
  obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp ht'
  exact Finset.mem_product.mpr ⟨ht _ fun h => (mem_sites hH.1 _).mp hx h.1,
    ht _ fun h => (mem_sites hH.2 _).mp hy h.2⟩

theorem translated (hS : IsRawField S) (z : Spacing → Spacing) (hs : 0 < s)
    (hH : H.Admissible) (hd : Fits H d) (hu : u ∈ box 1) (σ : SpinConfiguration 2) :
    Infrared.sample hS z (reciprocal s hs) H (shift u σ) =
      sumPair (box (side d s)) (fun t => price z (reciprocal s hs) H (-u+t.1, -u+t.2)) σ := by
  let a := reciprocal s hs
  let F (t : Site × Site) := price z a H (move (-u) t) * dipole t σ
  have hi : Function.Injective (move u) := Function.LeftInverse.injective (cancel u)
  have he : (∑ t ∈ (supportPair a hH).image (move u), F t) =
      ∑ t ∈ box (side d s) ×ˢ box (side d s), F t := by
    refine Finset.sum_subset (moved hH hd hs hu) fun t _ ht => ?_
    refine mul_eq_zero_of_left ?_ _
    by_contra hn
    apply ht
    refine Finset.mem_image.mpr ⟨move (-u) t, Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · apply (mem_sites hH.1 _).mpr
      intro h
      simp only [price, legWeight, h, mul_zero, zero_mul, not_true_eq_false] at hn
    · apply (mem_sites hH.2 _).mpr
      intro h
      simp only [price, legWeight, h, mul_zero, not_true_eq_false] at hn
    · simpa only [neg_neg] using cancel (-u) t
  rw [Finset.sum_image hi.injOn] at he
  rw [sample_spread hS z _ hH, sumPair, spread]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, link_read]
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold F
  rw [cancel, dipole_apply]
  rfl

theorem on_box (hS : IsRawField S) (z : Spacing → Spacing) (hs : 0 < s)
    (hH : H.Admissible) (hd : Fits H d) :
    Infrared.sample hS z (reciprocal s hs) H =
      sumPair (box (side d s)) (price z (reciprocal s hs) H) := by
  ext σ
  have hz : (0 : Site) ∈ box 1 := mem_box_norm.mpr (by simp)
  have he : shift 0 σ = σ := by funext x; simp [shift]
  simpa only [he, zero_add, neg_zero, Prod.mk.eta] using translated hS z hs hH hd hz σ

def slope (z : Spacing → Spacing) (s : ℕ) (hs : 0 < s) (H : Infrared.Dipole)
    (i : Fin 3) (t : Site × Site) : ℝ :=
  s * (price z (reciprocal s hs) H (-axisStep i + t.1, -axisStep i + t.2) -
    price z (reciprocal s hs) H t)

theorem slope_eq (hS : IsRawField S) (z : Spacing → Spacing) (hs : 0 < s)
    (hH : H.Admissible) (hd : Fits H d) (i : Fin 3) :
    (s:ℝ) • diff [i] (Infrared.sample hS z (reciprocal s hs) H) =
      sumPair (box (side d s)) (slope z s hs H i) := by
  ext σ
  rw [ContinuousMap.smul_apply, diff_cons, diff_nil, translated hS z hs hH hd (step_mem i),
    on_box hS z hs hH hd]
  simp only [sumPair, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum, slope, sub_mul, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window
end

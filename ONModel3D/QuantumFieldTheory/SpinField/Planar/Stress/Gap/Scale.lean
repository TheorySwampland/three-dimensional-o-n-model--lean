module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Band
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Mesh

/-!
# Comparable magnetic scales and invisible remainders

The magnetic unit is attached to the test. To pass from one mesh to
all comparable meshes, compactness of the scale ratios and the two-point
normalization provide a single bound for every fixed range of ratios.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {c : Part} {n k : ℕ → ℕ} {Z Y : Local c n}

private theorem ratio_mem {L n k : ℕ} (hL : 0 < L)
    (hn : 0 < n) (h₁ : k ≤ L * n) (h₂ : n ≤ L * k) :
    (mesh k).val / (mesh n).val ∈ Set.Icc (L : ℝ)⁻¹ (L : ℝ) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h₂; omega)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  rw [mesh_val hk, mesh_val hn, inv_div_inv]
  constructor
  · rw [le_div_iff₀ hk', inv_mul_le_iff₀ hL']
    exact_mod_cast h₁
  · exact (div_le_iff₀ hk').mpr (by exact_mod_cast h₂)

theorem bounded_unit_ratio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {L : ℕ} (hL : 0 < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i : ℕ in atTop, ∀ r : ℕ, r ≤ L * i → i ≤ L * r →
      (z (mesh r)).val / (z (mesh i)).val ≤ C := by
  by_contra! hf
  have hb (j : ℕ) : ∃ i r : ℕ, j < i ∧ r ≤ L * i ∧ i ≤ L * r ∧
      (j : ℝ) + 1 < (z (mesh r)).val / (z (mesh i)).val := by
    have hv := hf ((j : ℝ) + 1) (le_add_of_nonneg_left (Nat.cast_nonneg j))
    obtain ⟨i, ⟨r, hr, hi, ht⟩, he⟩ := (hv.and_eventually (eventually_gt_atTop j)).exists
    exact ⟨i, r, he, hr, hi, ht⟩
  choose i r hi hr hs hv using hb
  have hg : Tendsto i atTop atTop := tendsto_atTop_mono (fun j => (hi j).le) tendsto_id
  obtain ⟨t, ht, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq
    (fun j => ratio_mem hL (Nat.zero_le j |>.trans_lt (hi j)) (hr j) (hs j))
  have ht' : 0 < t := (inv_pos.mpr (Nat.cast_pos.mpr hL)).trans_le ht.1
  have hu := tendsto_magnetic_between_meshes hν hS h (a := mesh ∘ i ∘ φ)
    (b := mesh ∘ r ∘ φ) (mesh_vanishing.comp (hg.comp hφ.tendsto_atTop)) ht' hl
  have hbig : Tendsto (fun j => (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨j, h₁, h₂⟩ := ((hu.eventually_le_const (lt_add_one _)).and
    (hbig.eventually (eventually_ge_atTop (t ^ (-Δ))))).exists
  exact (hv (φ j)).not_ge (h₁.trans (add_le_add_left h₂ 1))

theorem band_change {m n k J L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (h₁ : k ≤ L * n) (h₂ : n ≤ L * k) {x : Fin m → Site}
    (hx : position (mesh k) ∘ x ∈ band m J) :
    position (mesh n) ∘ x ∈ band m (L * J) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h₂; omega)
  have h := ratio_mem hL hk h₂ h₁
  have hd : position (mesh n) ∘ x =
      ((mesh n).val / (mesh k).val) • (position (mesh k) ∘ x) :=
    funext fun i => Magnetic.position_change (mesh k) (mesh n) (x i)
  rw [hd]
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  refine band_scale hx (div_pos (mesh n).property (mesh k).property) h.2 ?_
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ hl).mp h.1

theorem pairing_change (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (a b : Spacing) {m : ℕ}
    (X : Observable) (l : Fin m → Fin 2) (x : Fin m → Site) :
    pairing ν X (spinWord z b l x) =
      ((z b).val / (z a).val) ^ m * pairing ν X (spinWord z a l x) := by
  have hz : 0 < (z a).val := (z a).property
  rw [pairing, pairing, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [spinWord, Finset.prod_mul_distrib, Fin.prod_const, div_pow]
  rw [mul_left_comm (_ / _) (X σ), ← mul_assoc (_ / _),
    div_mul_cancel₀ _ (pow_pos hz _).ne']

theorem Local.Presents.invisible (hp : Z.Presents ν z G 0)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop) :
    Z.Invisible ν (magneticTests z) := by
  intro L d hd
  obtain ⟨C, hC, hc⟩ := bounded_unit_ratio hν hS h (Nat.succ_pos L)
  have hcp := pow_pos (zero_lt_one.trans_le hC) L
  have hL : L ≤ (L + 1) * L := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
  filter_upwards [hn.eventually hc, hn.eventually (eventually_gt_atTop 0),
    hp ((L + 1) * L) _ (div_pos hd hcp)] with j hcj hn' hu
  intro b hb k hk hk' F hF
  obtain ⟨m, hm, l, x, hx, rfl⟩ := hF
  have hk₁ := hk.trans (Nat.mul_le_mul_right _ (Nat.le_succ L))
  have hk₂ := hk'.trans (Nat.mul_le_mul_right _ (Nat.le_succ L))
  have hy := band_change hn' (Nat.succ_pos L) hk₁ hk₂ hx
  have hbd := hu m ((hm.trans hb).trans hL) l x
    (band_mono (Nat.mul_le_mul_left _ hb) hy)
  rw [zero_mul, sub_zero] at hbd
  rw [pairing_change ν z (mesh (n j)), abs_mul, abs_of_pos
    (pow_pos (div_pos (z _).property (z _).property) _)]
  have hm' : ((z (mesh k)).val / (z (mesh (n j))).val) ^ m ≤ C ^ L :=
    (pow_le_pow_left₀ (div_nonneg (z _).property.le (z _).property.le) (hcj k hk₁ hk₂) _).trans
      (pow_le_pow_right₀ hC (hm.trans hb))
  exact (mul_le_mul hm' hbd (abs_nonneg _) hcp.le).trans_eq
    (mul_div_cancel₀ _ hcp.ne')

theorem pairing_add {F X Y : Observable} (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (hF : IsBoundedObservable F) :
    pairing ν (X + Y) F = pairing ν X F + pairing ν Y F := by
  simp only [pairing, Pi.add_apply, add_mul]
  exact integral_add ((hX.mul hF).integrable ν) ((hY.mul hF).integrable ν)

theorem Local.Presents.perturb {a b : ℝ} (hp : Z.Presents ν z G a)
    (hy : Y.Presents ν z G b) (r : ℝ) :
    (Z.perturb r Y).Presents ν z G (a + r * b) := by
  intro J d hd
  let e := d / (1 + |r|)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [hp J e he, hy J e he] with j hj hyj m hm l x hx
  have h₁ := hj m hm l x hx
  have h₂ := hyj m hm l x hx
  let f := spinWord z (mesh (n j)) l x
  let t := target G c l (position (mesh (n j)) ∘ x)
  change |pairing ν (Z.X j + r • Y.X j) f - (a + r * b) * t| ≤ d
  rw [pairing_add ν (Z.bounded _) ((Y.bounded _).smul _) (spinWord_bounded ..), pairing_smul]
  rw [show pairing ν (Z.X j) f + r * pairing ν (Y.X j) f - (a + r * b) * t =
    (pairing ν (Z.X j) f - a * t) + r * (pairing ν (Y.X j) f - b * t) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg r))).trans_eq ?_
  rw [← one_add_mul]
  exact mul_div_cancel₀ _ (by positivity)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end

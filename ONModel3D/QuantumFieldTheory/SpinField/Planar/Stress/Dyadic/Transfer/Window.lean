module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Gate

/-! The same reverse comparison works on every adjacent pair.
Its exponent is fixed before choosing the logarithmic depth.
The two nominal lengths differ by at most a factor two, which costs
a factor eight on the coarser intensity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : Grid.Law} {γ c C a D q A K α κ M : ℝ} {r n m : ℕ} {h : ℕ → ℝ}

theorem critical_window (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ γ c C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ {α κ : ℝ}, Parameters α κ → ∀ {A K a : ℝ}, 0 < A → 0 < K → 0 < a →
      ∀ D q : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n →
        let h := reportScale α κ
        let r := 2 * reportRadius h K A m
        let M := depth A (h m)
        Adjacent h n m ∧ 0 < r ∧ 1 ≤ M ∧ ReverseAt ν r γ c C ∧
          Heat.Weights γ c C a D q M := by
  obtain ⟨γ, c, C, hγ, hγ', hc, hC, hr⟩ := reverseMoment_of_twist hν ht
  refine ⟨γ, c, C, hγ, hγ', hc, hC, ?_⟩
  intro α κ hpair A K a hA hK ha D q
  let h := reportScale α κ
  have hs := reportScale_bound hpair.alpha hpair.kappa
  have h₁ : Tendsto (fun m => 2 * reportRadius h K A m) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (hs.tendsto_radius hK hA.le hpair.length)
  have h₂ : Tendsto (fun m => depth A (h m)) atTop atTop := by
    have hv : Tendsto (fun m => 1 + Real.log (1 / h m)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hs.tendsto_log
    exact (tendsto_rpow_atTop hA).comp hv
  have hw := Heat.eventually_weights D q hγ hγ' hc hC.le ha
  filter_upwards [hpair.adjacent, eventually_forall_ge_atTop.mpr
    ((h₁.eventually_gt_atTop 0).and ((h₁.eventually hr).and (h₂.eventually hw)))]
    with n hn hgood m hm hm'
  obtain ⟨hp, hv, hw'⟩ := hgood m hm
  have hnm := hn m hm hm'
  exact ⟨hnm, hp, depth_one hA.le hnm.fine (hnm.decrease.trans hnm.coarse), hv, hw'⟩

/-- A common leading constant for the prediction and moment estimates. -/
def coefficient (k : ℕ) (D : ℝ) : ℝ :=
  9 * (4 + 3 * D) * (k : ℝ) ^ 3

theorem coefficient_pos {k : ℕ} (hk : 0 < k) (hD : 0 ≤ D) : 0 < coefficient k D := by
  unfold coefficient
  positivity

theorem Nets.intensity_sum (N : Nets) (hn : N.length false = Mesh.length h n)
    (hm : N.length true = Mesh.length h m) (hadj : Adjacent h n m) :
    N.intensity true + N.intensity false ≤
      9 * (N.k : ℝ) ^ 3 * (Mesh.length h m)⁻¹ ^ 3 := by
  have hℓ : 0 < Mesh.length h n := hn ▸ N.length_pos false
  have hℓ' : 0 < Mesh.length h m := hm ▸ N.length_pos true
  have he : (Mesh.length h n)⁻¹ ≤ 2 * (Mesh.length h m)⁻¹ := by
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hℓ, div_mul_eq_mul_div, one_le_div hℓ']
    exact hadj.length_right
  rw [Nets.intensity, Nets.intensity, hn, hm]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) he 3) (by positivity))).trans_eq ?_
  ring

theorem Nets.pair_bound (N : Nets) (W : Grid.Window) (p : Part)
    {E F : Observable} (hn : N.length false = Mesh.length h n) (hm : N.length true = Mesh.length h m)
    (hadj : Adjacent h n m) (hr : 0 < r) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hν : IsFreeBoundaryState betaChi ν) (hp : ReverseAt ν r γ c C)
    (hw : Heat.Weights γ c C a D q M)
    (he : Cutoff ν r E (N.intensity true) a D q M)
    (hf : Cutoff ν r F (N.intensity false) a D q M)
    (hx : ∀ b, PalmEstimate (N.palmLaw b).toMeasure ν r (N.changes W ν p b) a D q M) :
    let B := coefficient N.k D * (Mesh.length h m)⁻¹ ^ 3
    let Z := fun b => N.intensity b • mean (N.palmLaw b).toMeasure
      (fun ξ => total r (N.changes W ν p b ξ))
    prediction (E - F) r + prediction (Z true - Z false) r ≤
      B * Real.exp (-(Heat.rate γ c a * M ^ γ)) ∧
      3 * (N.intensity true * (D * M ^ q) + N.intensity false * (D * M ^ q)) ≤ B * M ^ q := by
  let S := N.intensity true + N.intensity false
  have hS : 0 ≤ S := add_nonneg (N.intensity_pos true).le (N.intensity_pos false).le
  have hB : (4 + 3 * D) * S ≤ coefficient N.k D * (Mesh.length h m)⁻¹ ^ 3 := by
    refine (mul_le_mul_of_nonneg_left (N.intensity_sum hn hm hadj) (by positivity :
      0 ≤ 4 + 3 * D)).trans_eq ?_
    unfold coefficient
    ring
  constructor
  · refine (prediction_pair hw hp hν hr (N.intensity_pos true) (N.intensity_pos false)
      he hf (hx true) (hx false)).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hS).trans hB)
      (Real.exp_pos _).le
  have hq : 0 ≤ M ^ q := Real.rpow_nonneg (zero_le_one.trans hM) _
  have ht : 3 * D * S ≤ coefficient N.k D * (Mesh.length h m)⁻¹ ^ 3 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hS).trans hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hq)
  unfold S
  exact le_of_eq (by ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end

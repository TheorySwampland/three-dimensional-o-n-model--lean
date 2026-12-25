module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableBound
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Family
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Safe
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The law tilted in one plane is invariant under permutations of the axes outside
the plane, and the mean of the conditional ratio is the same for all planes.
Gibbs' variational inequality for a tilted law,
research/critical-state/work/moderate.md, section 7.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open LayerBridge.Capacity (mean_add mean_sub mean_mono mean_const_mul mean_const continuous_exchange)
open Large.Charge (rotateLayer rotateLayer_apply rotateLayer_preserving exists_permutation)
open scoped ComplexConjugate

variable {N : ℕ+} {I E : Type} [Fintype I] [Fintype E] {u v : E → I} {J : E → ℝ} {a b c d : Fin N}

theorem mean_permute (π : Equiv.Perm (Fin N)) (F : (I → Fin N → ℝ) → ℝ) :
    mean (exchange u v J) (fun σ : I → Spin N => F fun i k => (σ i).val (π k)) =
      mean (exchange u v J) fun σ : I → Spin N => F fun i k => (σ i).val k := by
  let U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm
  have hU (x : SpinSpace N) (k : Fin N) : U x k = x (π k) := by
    simp only [U]
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    rfl
  have ha (σ : I → Spin N) : exchange u v J (rotateLayer (fun _ => U) σ) = exchange u v J σ := by
    simp only [exchange, rotateLayer_apply, U.inner_map_map]
  have h := (rotateLayer_preserving fun _ : I => U).integral_comp
    (rotateLayer fun _ => U).measurableEmbedding
      fun σ : I → Spin N => (F fun i k => (σ i).val k) * Real.exp (exchange u v J σ)
  simp only [ha, rotateLayer_apply, hU] at h
  unfold mean
  exact congrArg (· / partition _) h

/-- Functions of the squared radii have the same mean in all planes. -/
theorem mean_plane (hab : a ≠ b) (hcd : c ≠ d) (F : (I → ℝ) → ℝ) :
    mean (exchange u v J) (fun σ : I → Spin N => F fun i => planar a b (σ i)) =
      mean (exchange u v J) fun σ : I → Spin N => F fun i => planar c d (σ i) := by
  obtain ⟨π,h1,h2⟩ := exists_permutation hcd hab
  have h := mean_permute (u := u) (v := v) (J := J) π fun x => F fun i => x i c ^ 2 + x i d ^ 2
  simp only [h1, h2] at h
  exact h

omit [Fintype I] in
theorem continuous_planar (i : I) : Continuous fun σ : I → Spin N => planar a b (σ i) := by
  have h (k : Fin N) : Continuous fun σ : I → Spin N => (σ i).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
  exact ((h a).pow 2).add ((h b).pow 2)

theorem planar_nonneg (s : Spin N) : 0 ≤ planar a b s := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem planar_le_one (hab : a ≠ b) (s : Spin N) : planar a b s ≤ 1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => s.val k ^ 2)
    (Finset.subset_univ {a,b}) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_pair hab] at h
  exact h.trans_eq (sum_sq s)

/-- The other planes have a mean squared radius which is not much smaller than the average. -/
theorem outer_le (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (t : E → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hZ : 0 ≤ mean (exchange u v J) (localRatio (N := N) (I := I) a b u v J 0 t))
    (h : mean (exchange u v J) (fun σ : I → Spin N => localRatio a b u v J 0 t σ *
        ∑ i, (planar a b (σ i) - 2 / N)) ≤
      η * Fintype.card I * mean (exchange u v J) (localRatio a b u v J 0 t)) :
    (2 / N - η) * Fintype.card I * mean (exchange u v J) (localRatio a b u v J 0 t) ≤
      mean (exchange u v J) fun σ : I → Spin N =>
        localRatio a b u v J 0 t σ * ∑ i, planar c d (σ i) := by
  classical
  let H : (I → Spin N) → ℝ := exchange u v J
  have hH : Continuous H := continuous_exchange u v J N
  let ρ : (I → Spin N) → ℝ := localRatio a b u v J 0 t
  have hρ : Continuous ρ := continuous_localRatio t
  let q (k : Fin N) : ℝ := mean H fun σ => ρ σ * ∑ i, (σ i).val k ^ 2
  have hv (k : Fin N) : Continuous fun σ : I → Spin N => ρ σ * ∑ i, (σ i).val k ^ 2 :=
    hρ.mul (continuous_finsetSum _ fun i _ => ((EuclideanSpace.proj k).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply i))).pow 2)
  have hq {k : Fin N} (hka : k ≠ a) (hkb : k ≠ b) : q k = q c := by
    have h1 := mean_permute (u := u) (v := v) (J := J) (Equiv.swap k c) fun x : I → Fin N → ℝ =>
      tableRatio u v J t (fun i => x i a ^ 2 + x i b ^ 2) * ∑ i, x i c ^ 2
    simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hka.symm hac,
      Equiv.swap_apply_of_ne_of_ne hkb.symm hbc] at h1
    simp only [q, ρ, localRatio_eq hab]
    exact h1
  let Z := mean H ρ
  have hsum : ∑ k, q k = Fintype.card I * Z := by
    have h1 (S : Finset (Fin N)) : ∑ k ∈ S, q k =
        mean H fun σ => ∑ k ∈ S, ρ σ * ∑ i, (σ i).val k ^ 2 := by
      induction S using Finset.induction_on with
      | empty => simp [LayerBridge.Capacity.mean_const hH]
      | @insert k S hk ih =>
        rw [Finset.sum_insert hk, ih, ← mean_add H (hv k) (continuous_finsetSum _ fun k _ => hv k) hH]
        refine congrArg _ (funext fun σ => ?_)
        rw [Finset.sum_insert hk]
    rw [h1, ← mean_const_mul]
    refine congrArg _ (funext fun σ => ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, q k = ((N:ℝ) - 2) * q c := by
    rw [Finset.sum_congr rfl fun k hk => hq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk), Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub]
    · norm_num
    · have h2 := Finset.card_le_univ ({a,b} : Finset (Fin N))
      rwa [Finset.card_pair hab, Fintype.card_fin] at h2
  have hsplit : q a + (q b + ((N:ℝ) - 2) * q c) = Fintype.card I * Z := by
    rw [← hsum, ← hrest, Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨hab.symm,Finset.mem_univ b⟩), Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hpl (k l : Fin N) : (mean H fun σ => ρ σ * ∑ i, planar k l (σ i)) = q k + q l := by
    rw [← mean_add H (hv k) (hv l) hH]
    refine congrArg _ (funext fun σ => ?_)
    simp only [planar, Finset.sum_add_distrib]
    ring
  have hh : q a + q b - 2 / N * Fintype.card I * Z ≤ η * Fintype.card I * Z := by
    refine le_of_eq_of_le ?_ h
    have hp : Continuous fun σ : I → Spin N => ρ σ * ∑ i, planar a b (σ i) :=
      hρ.mul (continuous_finsetSum _ fun i _ => continuous_planar i)
    have hr : Continuous fun σ : I → Spin N => 2 / N * Fintype.card I * ρ σ :=
      continuous_const.mul hρ
    rw [← hpl, ← mean_const_mul, ← mean_sub H hp hr hH]
    refine congrArg _ (funext fun σ => ?_)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hN : (4:ℝ) ≤ N := by
    have h2 := Finset.card_le_univ ({a,b,c,d} : Finset (Fin N))
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd,
      Fintype.card_fin] at h2
    exact_mod_cast h2
  have hqd : q d = q c := hq had.symm hbd.symm
  change (2 / N - η) * Fintype.card I * Z ≤ mean H fun σ => ρ σ * ∑ i, planar c d (σ i)
  rw [hpl, hqd]
  have hN0 : (0:ℝ) < N := by linarith only [hN]
  have hc0 : (0:ℝ) ≤ Fintype.card I * Z := mul_nonneg (Nat.cast_nonneg _) hZ
  have h3 : (1 - 2 / N - η) * (Fintype.card I * Z) ≤ ((N:ℝ) - 2) * q c := by
    linarith only [hsplit, hh]
  have h4 : ((N:ℝ) - 2) * ((2 / N - η) * (Fintype.card I * Z)) ≤
      2 * ((1 - 2 / N - η) * (Fintype.card I * Z)) := by
    have h5 : 2 * (1 - 2 / N - η) - ((N:ℝ) - 2) * (2 / N - η) = η * (N - 4) := by
      field_simp
      ring
    have h6 := mul_nonneg (mul_nonneg hη (sub_nonneg.mpr hN)) hc0
    rw [← h5] at h6
    linarith only [h6]
  have h7 : ((N:ℝ) - 2) * ((2 / N - η) * (Fintype.card I * Z)) ≤ ((N:ℝ) - 2) * (q c + q c) := by
    linarith only [h3, h4]
  have h8 := le_of_mul_le_mul_left h7 (by linarith only [hN])
  rwa [← mul_assoc] at h8

/-- Gibbs' variational inequality at the law with density proportional to `ρ`. -/
theorem variation {H ρ Θ : (I → Spin N) → ℝ} (hH : Continuous H) (hρ : Continuous ρ)
    (hΘ : Continuous Θ) (h0 : ∀ σ, 0 < ρ σ) (h1 : ∀ σ, 0 < Θ σ) (hZ : 0 < mean H ρ)
    (hm : 0 < mean H Θ) :
    mean H (fun σ => ρ σ * (Real.log (Θ σ) - Real.log (ρ σ))) + mean H ρ * Real.log (mean H ρ) ≤
      mean H ρ * Real.log (mean H Θ) := by
  let Z := mean H ρ
  let m := mean H Θ
  have hl : Continuous fun σ => ρ σ * (Real.log (Θ σ) - Real.log (ρ σ)) :=
    hρ.mul ((hΘ.log fun σ => (h1 σ).ne').sub (hρ.log fun σ => (h0 σ).ne'))
  have hr : Continuous fun σ => (Real.log m - Real.log Z - 1) * ρ σ + (Z / m) * Θ σ :=
    (continuous_const.mul hρ).add (continuous_const.mul hΘ)
  have h := mean_mono hH hl hr fun σ => by
    have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos (h1 σ) hZ) (mul_pos (h0 σ) hm))
    rw [Real.log_div (mul_pos (h1 σ) hZ).ne' (mul_pos (h0 σ) hm).ne',
      Real.log_mul (h1 σ).ne' hZ.ne', Real.log_mul (h0 σ).ne' hm.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (h0 σ).le
    have h4 : ρ σ * (Θ σ * mean H ρ / (ρ σ * mean H Θ) - 1) = Z / m * Θ σ - ρ σ := by
      have := (h0 σ).ne'
      have := hm.ne'
      simp only [Z, m]
      field_simp
    rw [h4] at h3
    linarith only [h3]
  have k1 : Continuous fun σ => (Real.log m - Real.log Z - 1) * ρ σ := continuous_const.mul hρ
  have k2 : Continuous fun σ => (Z / m) * Θ σ := continuous_const.mul hΘ
  rw [mean_add H k1 k2 hH, mean_const_mul,
    mean_const_mul] at h
  have h5 : Z / m * mean H Θ = Z := div_mul_cancel₀ _ hm.ne'
  rw [h5] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end

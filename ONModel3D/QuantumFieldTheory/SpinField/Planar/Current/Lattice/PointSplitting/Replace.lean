module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Result

/-!
# Replacing a pair of intermediate length by the current

The own scale of the pair and the quadratic transfer bound the residual at
all larger radii. The centered bonds differ from the bonds at the origin by
a displacement which is small against the radius, and this difference has
no limit against separated spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Stress.Fixed.Gap
open Stress.Fixed.Gap.Screen.Flow (atom atom_local prediction_sum)
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ C B A : ℝ}
    {ξ : ℕ → Site} {p : ℕ → ℕ}

/-- One bond at the origin in the units of the scale. -/
def bondSource (i : Fin 3) (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) : PointSource p where
  X j := ((p j : ℝ) ^ 2) • atom i
  r _ := 1
  bounded _ := (atom_local i).bounded.smul _
  support _ := fun _ _ h => congrArg (_ * ·) ((atom_local i).depends h)
  shrinks K := by simpa only [mul_one] using hp.eventually_ge_atTop K

theorem bond_degree (hi : Input ν S z μ M W K Δ G) (i : Fin 3) (hp : Tendsto p atTop atTop) :
    (bondSource i p hp).Degree 2 := by
  obtain ⟨E, hE, he⟩ := hi.bond
  refine ⟨4 * E, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
  have hs : ∀ N : ℕ, ∀ᶠ j in atTop, N * (reach (0 : Site) + 1) ≤ p j := fun N =>
    hp.eventually_ge_atTop _
  filter_upwards [floor_window (ξ := fun _ => 0) hs hu.1 hu.2.le] with j ⟨_, _, h₃, h₄⟩
  change prediction (((p j : ℝ) ^ 2) • atom i) _ ≤ _
  generalize ⌊u * (p j : ℝ)⌋₊ = k at h₃ h₄ ⊢
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr h₃
  have hu' := hu.1
  rw [prediction_smul, abs_of_nonneg (by positivity)]
  calc
    _ = ((p j : ℝ) / k) ^ 2 * ((k : ℝ) ^ 2 * prediction (atom i) k) := by field_simp
    _ ≤ (2 / u) ^ 2 * E := mul_le_mul (pow_le_pow_left₀ (by positivity) h₄ 2) (he k k le_rfl i)
      (mul_nonneg (by positivity) (prediction_nonneg _ _)) (by positivity)
    _ = _ := by
      rw [Real.rpow_neg hu'.le, Real.rpow_two]
      field_simp
      ring

theorem centered_axis (ξ : Site) (i : Fin 3) : centered ξ (axis i) = middle ξ i := by
  rw [centered, Finset.sum_eq_single i (fun j _ h => by
      rw [show (axis i : Point 2) j = 0 from Pi.single_eq_of_ne h _, zero_smul])
    (fun h => (h (Finset.mem_univ i)).elim),
    show (axis i : Point 2) i = 1 from Pi.single_eq_same i _, one_smul]

/-- A small displacement of the bonds is invisible at the scale. -/
theorem displacement_vanishes (hi : Input ν S z μ M W K Δ G) (hA : 2 < A)
    (hc : TailControl ν A) (h4 : Fourth ν A) (i : Fin 3)
    (hξ : Tendsto (fun j => reach (ξ j)) atTop atTop) (hp : Tendsto p atTop atTop)
    (hs : ∀ N : ℕ, ∀ᶠ j in atTop, N * (reach (ξ j) + 1) ≤ p j) :
    Tendsto (fun j => (p j : ℝ) ^ 2 * prediction (atom i - middle (ξ j) i) (p j)) atTop
      (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  let ε := (A - 2) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hA)
  have hp' := hp.comp hns
  have hd := bond_degree hi i hp'
  obtain ⟨φ, hφ, H, hH⟩ := hd.exists_profile hp' hi.free hi.raw hi.limit hi.twist
  have hq := hp'.comp hφ.tendsto_atTop
  have hm : Vanishing (mesh ∘ (p ∘ ns) ∘ φ) := mesh_vanishing.comp hq
  have hτ : Multiple G H (axis i) := by
    intro m l y hy
    have hx := Stencil.tendsto_config hm (tendsto_const_nhds (x := y))
    have hx' : Tendsto (fun j => position (mesh (p (ns (φ j)))) ∘
        (Fin.cons 0 (Stencil.site (mesh (p (ns (φ j)))) ∘ y) : Fin (m + 1) → Site)) atTop
        (𝓝 (withCenter y)) := by
      simp only [position_cons, position_zero]
      exact tendsto_const_nhds.finCons (A := fun _ : Fin (m + 1) => Point 2) hx
    have h₁ := hH.converges tendsto_id l [] _ _ hy hx'
    rw [one_mul] at h₁
    have h₂ := bond_limit_at hi hm i l hy hx (p := fun _ => 0)
      (tendsto_const_nhds.congr fun j => (position_zero _).symm)
    have hv : ∑ k, (axis i : Point 2) k * G (m + 1) (Fin.cons (vector k) (spin ∘ l))
        (withCenter y) = current G i l 0 y := by
      rw [Finset.sum_eq_single i (fun k _ h => by
          rw [show (axis i : Point 2) k = 0 from Pi.single_eq_of_ne h _, zero_mul])
        (fun h => (h (Finset.mem_univ i)).elim),
        show (axis i : Point 2) i = 1 from Pi.single_eq_same i _, one_mul]
      rfl
    rw [hv]
    refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
    filter_upwards [hq.eventually_gt_atTop 0] with j hj
    change _ = (bondSource i (p ∘ ns) hp').mixedWord ν z l (φ j) (Fin.cons 0 _)
    rw [PointSource.mixedWord_zero]
    change _ = pairing ν (((p (ns (φ j)) : ℝ) ^ 2) • atom i) _
    rw [pairing_smul]
    simp only [Function.comp_apply, mesh_val (show 0 < p (ns (φ j)) from hj), inv_inv]
    have h₀ (σ : SpinConfiguration 2) :
        QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ :=
      funext fun s => congrArg σ (zero_add s)
    simp only [h₀]
    rfl
  obtain ⟨ψ, hψ, hnull⟩ := null_difference hi (by dsimp only [ε]; linarith : 2 + ε < A) hε hc h4
    hq (hξ.comp (hns.comp hφ.tendsto_atTop))
    (fun N => (hns.comp hφ.tendsto_atTop).eventually (hs N))
    ((hd.along hφ.tendsto_atTop).mono (by linarith)) hH hτ
  refine ⟨φ ∘ ψ, ?_⟩
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  filter_upwards [null_uniform hi.twist (hq.comp hψ.tendsto_atTop) hnull one_pos (half_pos he)]
    with j hj
  have h := hj (p (ns (φ (ψ j)))) (by rw [one_mul]; rfl)
  have hx : (((bondSource i (p ∘ ns) hp').along hφ.tendsto_atTop).sub
      (bonds (fun j => ξ (ns (φ j))) (axis i) ((p ∘ ns) ∘ φ) fun N =>
        (hns.comp hφ.tendsto_atTop).eventually (hs N))).X (ψ j) =
      ((p (ns (φ (ψ j))) : ℝ) ^ 2) • (atom i - middle (ξ (ns (φ (ψ j)))) i) := by
    rw [smul_sub, ← centered_axis]
    rfl
  change prediction ((((bondSource i (p ∘ ns) hp').along hφ.tendsto_atTop).sub
    (bonds (fun j => ξ (ns (φ j))) (axis i) ((p ∘ ns) ∘ φ) fun N =>
      (hns.comp hφ.tendsto_atTop).eventually (hs N))).X (ψ j)) _ ≤ _ at h
  rw [hx, prediction_smul, abs_of_nonneg (by positivity)] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) (prediction_nonneg _ _))]
  exact h.trans_lt (half_lt_self he)

theorem residual_vanishes (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    (hq : QuadraticTransfer) (hA : 2 < A) (hc : TailControl ν A) (h4 : Fourth ν A)
    (hξ : Tendsto (fun j => reach (ξ j)) atTop atTop)
    (hs : ∀ N : ℕ, ∀ᶠ j in atTop, N * (reach (ξ j) + 1) ≤ p j) :
    Tendsto (fun j => (p j : ℝ) ^ 2 *
      prediction (residual ν (ξ j) (direction (ξ j))) (p j)) atTop (𝓝 0) := by
  obtain ⟨D, hD, N₀, h₀⟩ := hq.residual
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  obtain ⟨κ, N, hκ, hN⟩ := own_small hi hB hq hA hc h4 (by positivity : 0 < e / (2 * D))
  filter_upwards [hs (κ + 1), hξ.eventually_ge_atTop (max (max N N₀) 1)] with j hj hr
  have h₁ : N ≤ reach (ξ j) := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have h₂ : N₀ ≤ reach (ξ j) := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have h₃ : 1 ≤ reach (ξ j) := (le_max_right _ _).trans hr
  have h₄ : 2 * reach (ξ j) ≤ (κ + 1) * reach (ξ j) := Nat.mul_le_mul_right _ (by omega)
  have h₅ : (κ + 1) * reach (ξ j) ≤ p j :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hj
  have h := (h₀ ν (ξ j) (direction (ξ j)) _ (by omega) (by omega) (p j) h₅).trans
    (mul_le_mul_of_nonneg_left (hN (ξ j) h₁) hD.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) (prediction_nonneg _ _))]
  refine h.trans_lt ?_
  rw [show D * (e / (2 * D)) = e / 2 by field_simp]
  exact half_lt_self he

/-- The replacement for scales which leave the pair arbitrarily far behind. -/
theorem replaces_far (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    (hq : QuadraticTransfer) (hξ : Tendsto (fun j => reach (ξ j)) atTop atTop)
    (hs : ∀ N : ℕ, ∀ᶠ j in atTop, N * (reach (ξ j) + 1) ≤ p j) :
    Tendsto (fun j => (p j : ℝ) ^ 2 *
      prediction (pair ν (ξ j) 0 - directed (direction (ξ j))) (p j)) atTop (𝓝 0) := by
  obtain ⟨A, hA, h4, hc⟩ := fourthAndTail hi.free hi.twist
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono' atTop
    ((hs 1).mono fun j hj => (by omega : reach (ξ j) ≤ p j)) hξ
  have h₁ := residual_vanishes hi hB hq hA hc h4 hξ hs
  have h₂ := tendsto_finsetSum Finset.univ fun (i : Fin 3) _ =>
    displacement_vanishes hi hA hc h4 i hξ hp hs
  have h := h₁.add h₂
  simp only [Finset.sum_const_zero, add_zero] at h
  refine squeeze_zero (fun j => mul_nonneg (sq_nonneg _) (prediction_nonneg _ _))
    (fun j => ?_) h
  have he : pair ν (ξ j) 0 - directed (direction (ξ j)) =
      residual ν (ξ j) (direction (ξ j)) -
        ∑ i, direction (ξ j) i • (atom i - middle (ξ j) i) := by
    simp only [residual, centered, directed, smul_sub, Finset.sum_sub_distrib]
    abel
  have hb (i : Fin 3) : IsBoundedObservable (atom i - middle (ξ j) i) :=
    (atom_local i).bounded.sub (middle_bounded (ξ j) i)
  have hbs : IsBoundedObservable (∑ i, direction (ξ j) i • (atom i - middle (ξ j) i)) := by
    rw [show (∑ i, direction (ξ j) i • (atom i - middle (ξ j) i)) =
      fun σ => ∑ i, (direction (ξ j) i • (atom i - middle (ξ j) i)) σ by
        funext σ; exact Finset.sum_apply σ _ _]
    exact IsBoundedObservable.sum _ fun i => (hb i).smul _
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((prediction_sub_le (residual_bounded ν _ _) hbs _).trans
    (add_le_add le_rfl (prediction_sum (T := Finset.univ)
      (F := fun i => direction (ξ j) i • (atom i - middle (ξ j) i))
      (fun i _ => (hb i).smul _) (p j)))) (sq_nonneg _)).trans ?_
  rw [mul_add, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [prediction_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (prediction_nonneg _ _)
    (direction_component _ i)) (sq_nonneg _)

/-- S20 (1), second line, along arbitrary sequences. -/
theorem replaces (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    (hq : QuadraticTransfer) : Replaces ν := by
  intro ξ p hξ hr
  have hξ' := reach_atTop hξ
  let q (k : ℕ) : ℕ := if p k = 0 then (k + 1) * (reach (ξ k) + 1) else p k
  have hs : ∀ N : ℕ, ∀ᶠ k in atTop, N * (reach (ξ k) + 1) ≤ q k := by
    intro N
    filter_upwards [hξ.eventually_ge_atTop 1, eventually_ge_atTop N,
      hr.eventually_lt_const (by positivity : (0 : ℝ) < (3 * N + 1 : ℝ)⁻¹)] with k h₁ h₂ h₃
    dsimp only [q]
    split_ifs with h
    · exact Nat.mul_le_mul_right _ (by omega)
    · have hp : 0 < (p k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      have h₄ : (reach (ξ k) : ℝ) + 1 ≤ 3 * radius (displacement (ξ k)) := by
        linarith only [reach_lt (ξ k), h₁]
      have h₅ : (3 * (N : ℝ) + 1) * radius (displacement (ξ k)) ≤ p k := by
        rw [div_lt_iff₀ hp, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h₃
        linarith only [h₃]
      have h₆ : (N : ℝ) * (reach (ξ k) + 1) ≤ p k := by
        calc
          _ ≤ (N : ℝ) * (3 * radius (displacement (ξ k))) :=
            mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)
          _ ≤ (3 * (N : ℝ) + 1) * radius (displacement (ξ k)) := by linarith only [h₁]
          _ ≤ _ := h₅
      exact_mod_cast h₆
  refine squeeze_zero (fun k => mul_nonneg (sq_nonneg _) (prediction_nonneg _ _))
    (fun k => ?_) (replaces_far hi hB hq hξ' hs)
  dsimp only [q]
  split_ifs with h
  · rw [h, Nat.cast_zero, zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg (sq_nonneg _) (prediction_nonneg _ _)
  · exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end

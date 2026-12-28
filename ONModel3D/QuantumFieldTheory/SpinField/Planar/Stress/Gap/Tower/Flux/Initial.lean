module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Price

/-! # The first wall has degree p + 1 − k -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Visitor (unitShell compact_unitShell)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {V : ι → PointSource n}
    {i : ι} {τ : Fin 3 × Fin 3 → ι} {A : Point 2 → Tensor} {k : ℕ}
    {t p : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : PointSource.Collection ι} {m : ℕ}


private theorem powers {C D E M : ℝ} (ht : 0 < t) (p : ℝ) (k : ℕ) :
    t^(2+k) * (M * (C^2 * (D * t^(-p) * (E * t^(-(3:ℝ)))))) =
      (M * (C^2 * (D * E))) * t^(-(p+1-k)) := by
  rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_ofNat]
  have he : -(p + 1 - k) = (2 + (k : ℝ)) + (-p + -3) := by ring
  rw [he, Real.rpow_add ht (2 + (k : ℝ)) (-p + -3), Real.rpow_add ht (-p)]
  ring

theorem outer_price (hn : Tendsto n atTop atTop) (ht : 0 < t) (D s : ℝ) :
    ∀ᶠ j in atTop, D * t ^ (-s) ≤
      (D / (16 : ℝ) ^ (-s) + 1) * ((mesh (n j)).val * outer n t j) ^ (-s) := by
  have h := (PointSource.fraction_limit hn ht).const_mul 16
  have he : Tendsto (fun j => (mesh (n j)).val * outer n t j) atTop (𝓝 (16*t)) := by
    refine h.congr' (.of_forall fun j => ?_)
    simp only [outer, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
  have hu := he.rpow_const (p := -s) (Or.inl (by positivity))
  refine (hu.const_mul (D / (16 : ℝ) ^ (-s) + 1)).eventually_const_le ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) ht.le, add_mul, one_mul,
    ← mul_assoc (D / _) _ _, div_mul_cancel₀ _ (by positivity)]
  exact lt_add_of_pos_right _ (by positivity)

/-- No normalization of the stress label is needed here except the degree
three prediction estimate. The scale and cost are uniform in the shell radius. -/
theorem initial_wall (hw : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : (V i).Degree p) (hdτ : ∀ c, (V (τ c)).Degree 3) (hA : ContinuousOn A unitShell) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      DependsOn (F V i τ A k t j) (box (outer n t j) : Set Site) ∧
      prediction (F V i τ A k t j) (outer n t j) ≤
        B * ((mesh (n j)).val * outer n t j) ^ (-(p+1-k)) := by
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner hw
  obtain ⟨D, hD, he⟩ := inner_degree hd
  obtain ⟨E, hE, hf⟩ := inner_tensor hdτ
  let P := mass A * (C^2 * (D * E))
  have hm := mass_pos A
  refine ⟨P / (16:ℝ)^(-(p+1-k)) + 1, by unfold P; positivity, ?_⟩
  filter_upwards [he, hf, self_mem_nhdsWithin] with t he' hf' ht
  have ht' : 0 < t := ht
  have hu : 0 < t / 128 := by positivity
  have hs := (V i).support_fraction hu
  have hT := eventually_all.mpr (fun c => (V (τ c)).support_fraction hu)
  filter_upwards [he', hf', hs, hT, covers hn ht', outer_price hn ht' P (p+1-k),
    (fraction_grows hn hu).eventually_ge_atTop 2] with j hj hj' hs hT hcell hpow hr
  refine ⟨support ht' hs hT, ?_⟩
  refine le_trans ?_ hpow
  unfold P
  rw [← powers ht']
  refine price ht' hA hcell (by positivity) ?_
  intro a b x hx
  have hx' := dependsOn_box_mono hs ((V i).support j)
  have hy' := dependsOn_box_mono (hT (a,b)) ((V (τ (a,b))).support j)
  refine (price_two ht' hx hC hr (hc _ hr) ((V i).bounded j)
    ((V (τ (a,b))).bounded j) hx' hy').trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hj (hj' (a,b)) (prediction_nonneg ..) (by positivity)) (sq_nonneg _)

theorem initial_of_degree (hw : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hi : (V i).Singlet) (hd : (V i).Degree p) (hτ : ∀ c, (V (τ c)).Singlet)
    (hdτ : ∀ c, (V (τ c)).Degree 3) (hA : ContinuousOn A unitShell) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      IsScalarProbe (F V i τ A k t j) ∧
      DependsOn (F V i τ A k t j) (box (outer n t j) : Set Site) ∧
      prediction (F V i τ A k t j) (outer n t j) ≤
        B * ((mesh (n j)).val * outer n t j) ^ (-(p+1-k)) := by
  obtain ⟨B,hB,hb⟩ := initial_wall hw hn hd hdτ hA k
  exact ⟨B,hB,hb.mono fun _ ht => ht.mono fun _ hj => ⟨scalar hi hτ _ _ _ _,hj⟩⟩

open Shell.Visitor (Schedule)

variable {Δ B C : ℝ} {z : Spacing → Spacing} {R : ℕ → ℕ+}

/-- The fixed stress probes may be represented with different support radii
as long as their readings are the same, term for term. -/
theorem initial (hw : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hi : (V i).Singlet) (hd : (V i).Degree p) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hτ : ∀ c, (V (τ c)).X = (PointSource.stress hn hs (Insertion.pair c)).X)
    (hA : ContinuousOn A unitShell) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      IsScalarProbe (F V i τ A k t j) ∧
      DependsOn (F V i τ A k t j) (box (outer n t j) : Set Site) ∧
      prediction (F V i τ A k t j) (outer n t j) ≤
        D * ((mesh (n j)).val * outer n t j) ^ (-(p+1-k)) := by
  refine initial_of_degree hw hn hi hd ?_ ?_ hA k
  · intro c j
    rw [hτ]
    exact Infinity.physical_scalar ..
  · intro c
    rw [PointSource.Degree, hτ]
    exact Compact.Active.stress_degree hn hs (Insertion.pair_symm c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux
end

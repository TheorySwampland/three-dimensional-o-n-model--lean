module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Truncate

/-! Bounded rescaled trajectories have no projection onto lower
powers. The initial radius is explicit so the resulting remainder
can be used uniformly over compact families of test vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t s p : ℝ}
    {E : Submodule ℝ (Space G Δ)} {x : Space G Δ}

/-- A radial state at widths up to a fixed starting radius. -/
structure Propagates (G : ScalarStressKernel 2 (Fin 2)) (Δ a r : ℝ)
    (u : ℝ → Space G Δ) : Prop where
  positive : 0 < r
  scale : ∀ t, UnitRadius t → u (t * r) = t ^ (-a) • flow G Δ t (u r)
  bounded : ∃ C : ℝ, ∀ᶠ h in 𝓝[>] 0, ‖u h‖ ≤ C

variable {a r : ℝ} {u : ℝ → Space G Δ}

theorem Propagates.pair (h : Propagates G Δ a r u)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {d : ℝ} (hx : Mode G Δ d x) (ht : UnitRadius t) :
    t ^ (a - d) * ⟪x, u (t * r)⟫ = ⟪x, u r⟫ := by
  rw [h.scale _ ht, real_inner_smul_right, ← flow_symm hc hb ht,
    hx t ht, real_inner_smul_left, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add ht.1, ← Real.rpow_add ht.1, show a - d + -a + d = 0 by ring,
    Real.rpow_zero, one_mul]

theorem Propagates.below (h : Propagates G Δ a r u)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {d : ℝ} (hx : Mode G Δ d x) (hd : d < a) : ⟪x, u r⟫ = 0 := by
  obtain ⟨C, hC⟩ := h.bounded
  have he : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [zero_mul, id_eq] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
          (s := Set.Ioi 0))).mul_const r)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos ht h.positive
  have hp : Tendsto (fun t : ℝ => t ^ (a - d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (sub_pos.mpr hd).ne'] using
      ((Real.continuous_rpow_const (sub_pos.mpr hd).le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht := hp.mul_const (‖x‖ * C)
  rw [zero_mul] at ht
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [he.eventually hC, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)]
      with t hc' ht₀ ht₁
  have htu : UnitRadius t := ⟨ht₀, ht₁.le⟩
  rw [← h.pair hc hb hx htu, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htu.1 _)]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)))
    (Real.rpow_nonneg htu.1.le _)

namespace Modes

def power (b : Modes G Δ p) (a : ℝ) (i : Index G Δ p) : ℝ := max 0 (b.degree i - a)

theorem weighted_component (b : Modes G Δ p) (h : Propagates G Δ a r u)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (i : Index G Δ p) :
    t ^ (-a) • (t ^ b.degree i • b.component (u r) i) =
      t ^ b.power a i • b.component (u r) i := by
  rcases lt_or_ge (b.degree i) a with hd | hd
  · rw [component, h.below hc hb (b.law i) hd, zero_smul, smul_zero, smul_zero, smul_zero]
  · rw [smul_smul, ← Real.rpow_add ht.1, power, max_eq_right (sub_nonneg.mpr hd),
      sub_eq_add_neg, add_comm (-a)]

theorem approximate (b : Modes G Δ p) (h : Propagates G Δ a r u)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (ht : UnitRadius t) :
    ‖u (t * r) - ∑ i, t ^ b.power a i • b.component (u r) i‖ ≤
      t ^ (p - a) * ‖u r‖ := by
  have he := mul_le_mul_of_nonneg_left (b.truncate hc hb hp ht (u r))
    (Real.rpow_nonneg ht.1.le (-a))
  rw [← Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le (-a))] at he
  rw [← norm_smul, smul_sub, Finset.smul_sum, ← h.scale _ ht,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le (-a)), ← mul_assoc, ← Real.rpow_add ht.1,
    show -a + p = p - a by ring] at he
  simpa only [b.weighted_component h hc hb ht] using he

end Modes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end

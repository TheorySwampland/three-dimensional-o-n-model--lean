module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Rate

/-!
# Exponential separation implies finite rank

Every finite portion of the rank supplies one nonzero Gram
determinant. Its constant can be arbitrarily small because the
number of annuli tends to infinity after the test family is fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace
open Filter

variable {X : Type*} {G : ScalarStressKernel 2 (Fin 2)} {Δ p a b C : ℝ}
    {V : Submodule ℝ (Space G Δ)} {F : X → Space G Δ} {rate : ℕ → ℝ}

theorem scale_valid (ha : UnitRadius a) (hb : UnitRadius b) (n : ℕ) : UnitRadius (a * b^n) :=
  ha.mul ⟨pow_pos hb.1 n,pow_le_one₀ hb.1.le hb.2⟩

private theorem scale_power (ha : UnitRadius a) (hb : UnitRadius b) (p d : ℝ) (k n : ℕ) :
    ((a*b^n)^p)^k * d = ((a^p)^k * d) * ((b^p)^k)^n := by
  have he : (b^n)^p = (b^p)^n := by
    rw [← Real.rpow_natCast_mul hb.1.le,← Real.rpow_mul_natCast hb.1.le,mul_comm]
  rw [Real.mul_rpow ha.1.le (pow_nonneg hb.1.le n),he,mul_pow,← pow_mul,
    Nat.mul_comm n k,pow_mul,mul_right_comm]

theorem Upper.rate_lower (hu : Upper F a b rate)
    (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ha : UnitRadius a) (hb : UnitRadius b)
    (hF : Dense (Submodule.span ℝ (Set.range F) : Set (Space G Δ)))
    (hl : Lower V p) {k : ℕ} (hk : (k : Cardinal) ≤ Module.rank ℝ V) :
    (b^p)^k ≤ rate k := by
  obtain ⟨f,d,hd,hf⟩ := hl.test hc ho hF hk
  obtain ⟨D,hD,he⟩ := hu k f
  refine compare_bases (pow_pos (Real.rpow_pos_of_pos hb.1 _) _)
    (mul_pos (pow_pos (Real.rpow_pos_of_pos ha.1 p) k) hd) hD fun n => ?_
  rw [← scale_power ha hb]
  exact (hf _ (scale_valid ha hb n)).trans (he n)

theorem Upper.finite (hu : Upper F a b rate)
    (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ha : UnitRadius a) (hb : UnitRadius b)
    (hF : Dense (Submodule.span ℝ (Set.range F) : Set (Space G Δ)))
    (hl : Lower V p) (hr : ∀ᶠ k in atTop, rate k < (b^p)^k) :
    FiniteDimensional ℝ V := by
  obtain ⟨k,hk⟩ := hr.exists
  have h : Module.rank ℝ V < k := lt_of_not_ge fun h' =>
    hk.not_ge (hu.rate_lower hc ho ha hb hF hl h')
  exact Module.rank_lt_aleph0_iff.mp (h.trans Cardinal.natCast_lt_aleph0)

theorem Upper.count (hu : Upper F a b (fun k => C^k / Real.sqrt (k.factorial : ℝ)))
    (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ha : UnitRadius a) (hb : UnitRadius b) (hC : 0 < C)
    (hF : Dense (Submodule.span ℝ (Set.range F) : Set (Space G Δ)))
    (hl : Lower V p) :
    FiniteDimensional ℝ V ∧
      (Module.finrank ℝ V : ℝ) ≤ Real.exp 1 * C^2 / (b^p)^2 := by
  have hstep := @count_bound (b^p) C (Real.rpow_pos_of_pos hb.1 _) hC
  have hf : FiniteDimensional ℝ V := by
    refine hu.finite hc ho ha hb hF hl ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (Real.exp 1 * C^2 / (b^p)^2))] with k hk
    exact lt_of_not_ge fun h => hk.not_ge (hstep h)
  exact ⟨hf,hstep (hu.rate_lower hc ho ha hb hF hl (Module.finrank_eq_rank ℝ V).le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end

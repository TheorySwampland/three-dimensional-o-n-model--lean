module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Delete.Window

/-! Deletion of a thin set in the presence of a small source, with one
width for all couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Delete

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Delete
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

open Joint

open Critical NonGaussian Construction Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {Ω A B S T : Finset Site} {D E : Finset LatticeBond}
    {β C : ℝ} {o : ↥Ω}

def Estimates (β : ℝ) (n w K : ℕ) (c ε : ℝ) : Prop :=
  ∀ {l : ℕ}, 3 ≤ l → ∀ (Ω : Finset Site) (o : ↥Ω) (D E : Finset LatticeBond)
    (U S Z : Finset Site), AtScale n w K c U Z (box (16*l) ∪ S) →
    Disjoint S (core l) → box (16*l) ⊆ Ω → S ⊆ Ω →
    D ⊆ internalBonds Ω → E ⊆ D → internalBonds (box (16*l)) ⊆ E →
    (∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U) →
    ∀ {X H : Observable}, Continuous X →
      DependsOn X (box l : Set Site) → Continuous H → DependsOn H (S : Set Site) →
      (∀ σ, |H σ| ≤ 1) →
      |read β o D (fun σ => X σ * H σ) - read β o E (fun σ => X σ * H σ)| ≤
        ε * ∫ σ, |X σ| ∂(freeCube β l).toMeasure

theorem weighted_deletion (ht : Current.BoundedTwist) {c ε : ℝ}
    (hc : 0 < c) (K : ℕ) (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ γ * n →
      ∀ β : ℝ, Coupling β → Estimates β n w K c ε := by
  obtain ⟨C, hC⟩ := uniform_ring ht
  let d := ε / (3 * Real.exp (2 * C^2))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨γ, hγ, h⟩ := local_of_twist ht hc K hd
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [h] with n hn w hw hw' β hβ l hl Ω o D E U S Z ha hs hΩ hS hD hE hcore hU
    X H hX hx hH hh hb
  refine (weighted (hn w hw hw' β hβ) hd.le ha hl hs hΩ hS hD hE hcore hU
    (hC hl Ω S hs) o hX hx hH hh hb).trans_eq ?_
  unfold d
  field_simp

/-- At every sufficiently large fixed denominator the same tolerance
holds for all sufficiently large integer distances. -/
theorem eventual (ht : Current.BoundedTwist) {c ε : ℝ}
    (hc : 0 < c) (K : ℕ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, Coupling β →
      Estimates β n (n / M) K c ε := by
  obtain ⟨γ, hγ, hu⟩ := weighted_deletion ht hc K he
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop γ⁻¹] with M hM h
  have ha : (1 : ℝ) ≤ γ * M := by
    simpa [mul_comm] using (inv_lt_iff_one_lt_mul₀ hγ).mp h |>.le
  filter_upwards [hu, eventually_ge_atTop M] with n hn hn'
  refine hn _ ((Nat.le_div_iff_mul_le hM).mpr (by simpa using hn')) ?_
  have hx : ((n / M : ℕ) : ℝ) * M ≤ n := by exact_mod_cast Nat.div_mul_le_self n M
  calc
    _ ≤ (γ * M) * ((n / M : ℕ) : ℝ) := le_mul_of_one_le_left (by positivity) ha
    _ = γ * (((n / M : ℕ) : ℝ) * M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hγ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Delete
end

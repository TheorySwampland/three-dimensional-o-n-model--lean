module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Compare

/-! A fixed horizontal window suffices for each even second-difference test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

theorem truncate (hβ : 0 < β) (hb : Bands N β) (hm : 0 < m) (he : Even m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ L in widths,
      total N L β (test m) ≤ window N β (place (M := M) L) (test m) + ε := by
  have hN : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.pos
  let η := ε / 3
  have hη : 0 < η := by unfold η; positivity
  let r := η / ((N.val : ℝ) / β)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨δ,hδ,ha⟩ := approximate hm he hr
  obtain ⟨C,hC,c,hc,h⟩ := hb δ hδ
  obtain ⟨M,hM⟩ := exists_nat_gt (32*C*decaySum c / η)
  have hp := decaySum_nonneg hc
  have hM' : 0 < M := Nat.cast_pos.mp ((by positivity : 0 ≤ 32*C*decaySum c / η).trans_lt hM)
  have ht : 32*C/M * decaySum c ≤ η := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr hM'),mul_comm η]
    exact ((div_lt_iff₀ hη).mp hM).le
  refine ⟨M,hM',?_⟩
  filter_upwards [width_large M,h] with L hL h
  have hP : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  let v := η/((L.val : ℝ)^2*C)
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨a,ha⟩ := ha v hv
  have hs := total_majorize N L hβ.le (fun t => (ha t).2.2.1)
  have ht' := compare_band (a := a) hM' hL hC hc hη (fun x =>
    h x a 8 v (by norm_num) hv.le (fun t => (ha t).2.2.2.1) (fun t => (ha t).2.2.2.2))
  have hw := window_mono N hβ.le (place (M := M) L) (fun t => (ha t).2.1)
  have hu : r * total N L β (diff 1) ≤ η :=
    (mul_le_mul_of_nonneg_left (total_one N L hβ) hr.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  linarith only [hs,ht',hu,hw,ht,show 3*η=ε by unfold η; ring]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end

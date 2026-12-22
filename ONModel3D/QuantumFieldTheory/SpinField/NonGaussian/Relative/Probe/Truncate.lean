module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Error
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Uniform

/-! Transfer a full first moment to any residual graph that is pristine in a sufficiently large neighborhood. All face estimates are used in the auxiliary free volume before passing to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Bridge Threshold
open Bridge.Prediction Bridge.Marked
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {o : Site} {R r : ℕ} {a b : ↥Λ} {T Y : Finset ↥Λ}
  {m α : ℝ} {q : ↥Λ → ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Critical (slidingConstant slidingConstant_pos)
variable {i L : ℕ} {ρ C ε : ℝ} {x y : Site} {D U V S : Finset Site}
open StatisticalMechanics.PhaseDiagram.XY (freeLaw)

theorem sub (o : Site) (hL : 16 ≤ L) (r : ℕ) : region o (8*r) ⊆ region o (L*r) :=
  region_mono o (Nat.mul_le_mul_right r (by omega))

theorem restrict_first (hν : IsFreeBoundaryState betaChi ν)
    (hε : 0 < ε) (hC : 0 < C)
    (hs : ∀ o i, ∀ᶠ Λ : Finset Site in atTop, Second ν ρ C o i Λ)
    (hL : 16 ≤ L)
    (he : ∀ r : ℕ, 0 < r → (r:ℝ)^3 * (12*axial ν (L*r)) ≤ ε/C*ε*boxSum ν r)
    (hx : x ∈ region o (8*2^i)) (hv : V ⊆ region o (8*2^i)) (hd : D ⊆ region o (8*2^i))
    (hc : V.card ≤ (2^i)^3) :
    first ν x V D / duration ν ρ i ≤
      first (freeLaw betaChi (region o (L*2^i))) x V D / duration ν ρ i + ε * boxSum ν (2^i) := by
  have hf := faces_uniform hν hL hx hv
  refine le_of_tendsto ((tendsto_first hν x V D).div_const (duration ν ρ i)) ?_
  filter_upwards [hs o i,hf,eventually_ge_atTop (region o (L*2^i))] with Ω hΩ hh hi
  let B := region o (L*2^i)
  have hu := sub o hL (2^i)
  let j : ↥Ω := ⟨x,hi (hu hx)⟩
  let A := observedSites Ω V
  let Z := observedSites Ω D
  have ht : points A = V := lifted_points (hv.trans (hu.trans hi))
  have hz : points Z = D := lifted_points (hd.trans (hu.trans hi))
  have h₂ := hΩ j A Z hx (ht.symm ▸ hv) (hz.symm ▸ hd)
  have hm : A.card ≤ (2^i)^3 := by rw [← points_card,ht]; exact hc
  have hcost : (A.card:ℝ) * (12*axial ν (L*2^i)) ≤ ε/C*ε*boxSum ν (2^i) := by
    refine le_trans ?_ (he _ (by positivity))
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (axial_nonneg hν _))
    exact_mod_cast hm
  have hr := removed hν (restrict_nonneg Ω B) (restrict_le _ _)
    (o := o) (R := L*2^i) (fun z hz' => ite_eq_left (mem_region.mpr hz'))
    (Y := Z) (fun z hz' => ite_eq_left (hu (hd (hz ▸ (points_in Z).mpr hz'))))
    (a := j) (mem_region.mp (hu hx)) hε hC (duration_pos hν ρ i)
    (T := A) (fun b hb e => hh j b rfl ((mem_observedSites _ _ _).mp hb) e) hcost h₂
  rw [first_full,first_restricted hi (hu hx) (by rw [ht]; exact hv.trans hu)
    (by rw [hz]; exact hd.trans hu),ht,hz] at hr
  exact hr

theorem approximate (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hε : 0 < ε) :
    ∃ L : ℕ, 16 ≤ L ∧ ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {a : ↥Λ} {T Y : Finset ↥Λ} {i o},
      region o (L*2^i) ⊆ Λ → 0 ≤ q → (∀ z : ↥Λ, z.val ∈ region o (L*2^i) → q z = 1) →
      a.val ∈ region o (8*2^i) → points T ⊆ region o (8*2^i) → points Y ⊆ region o (8*2^i) →
      T.card ≤ (2^i)^3 →
      first ν a.val (points T) (points Y) ≤ Trial.markMass (freeGraph betaChi_pos.le Λ) q a T Y +
        ε * boxSum ν (2^i) * duration ν ρ i := by
  obtain ⟨K,hK,hs⟩ := second_uniform hν hρ hρ'
  obtain ⟨M,hM,hm⟩ := tiny hν (mul_pos (div_pos hε hK) hε)
  refine ⟨M,hM,?_⟩
  intro Ω p j A D n u hv hp hq hj ha hd hc
  have ht := restrict_first hν hε hK hs hM hm hj ha hd (by rwa [points_card])
  have hu := sub u hM (2^n)
  have hr := first_le hv hp hq (a := j) (hu hj) (ha.trans hu) (hd.trans hu)
  have hpos := duration_pos hν ρ n
  have he := (div_le_iff₀ hpos).mp ht
  rw [add_mul,div_mul_cancel₀ _ hpos.ne'] at he
  exact he.trans (add_le_add hr le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Result

/-! Enclose the ordinary probes and their forward marks in one larger dyadic block. Its row mass controls the second moment at the original time scale. -/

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

def base (o : Site) (i : ℕ) : Site := fun k => o k - ↑(16*2^i:ℕ)

def frame (o : Site) (i : ℕ) := block (base o i) (5+i)

theorem frame_mem : x ∈ frame o i ↔ ∀ j : Fin 3,
    -(↑(16*2^i:ℕ):ℤ) ≤ x j - o j ∧ x j - o j < ↑(16*2^i:ℕ) := by
  rw [frame,block,Encounter.mem_cube]
  rw [pow_add,show (2:ℕ)^5 = 32 by decide]
  simp only [base]
  exact forall_congr' fun j => by omega

theorem frame_inside (o : Site) (i : ℕ) : region o (8*2^i) ⊆ frame o i := by
  intro x hx
  rw [mem_region,box_mem_iff] at hx
  refine frame_mem.mpr fun j => ?_
  have h := hx j
  rw [Pi.sub_apply] at h
  have hp : 0 < (2:ℕ)^i := by positivity
  omega

theorem frame_outside (o : Site) (i : ℕ) : frame o i ⊆ region o (16*2^i) := by
  intro x hx
  rw [mem_region,box_mem_iff]
  intro j
  rw [Pi.sub_apply]
  exact ⟨(frame_mem.mp hx j).1,(frame_mem.mp hx j).2.le⟩

theorem frame_span (hx : x ∈ frame o i) (hy : y ∈ frame o i) :
    y-x ∈ box (32*2^i) := by
  rw [box_mem_iff]
  intro j
  have h₁ := frame_mem.mp hx j
  have h₂ := frame_mem.mp hy j
  rw [Pi.sub_apply]
  omega

theorem frame_row (hν : IsFreeBoundaryState betaChi ν) (hq : q ≤ 1)
    (ha : a.val ∈ frame o i) :
    ∑ b ∈ observedSites Λ (frame o i), response G q a b ≤
      slidingConstant * 32^2 * boxSum ν (2^i) := by
  refine (sum_response_le hν hq a (fun b hb => frame_span ha
    ((mem_observedSites _ _ _).mp hb))).trans ?_
  simpa only [Nat.cast_ofNat] using
    NearLeg.box_multiple hν (by positivity : 0 < (2:ℕ)^i) (by decide : 0 < 32)

theorem frame_lower (hν : IsFreeBoundaryState betaChi ν) (hL : Shrink ν L)
    (hΛ : region o (L*(16*2^i)) ⊆ Λ) (hq : 0 ≤ q)
    (hclean : ∀ z : ↥Λ, z.val-o ∈ box (L*(16*2^i)) → q z = 1) :
    frame o i ⊆ Λ ∧ Pristine ν q (observedSites Λ (frame o i)) := by
  have hsub := (frame_outside o i).trans (region_mono o
    (Nat.le_mul_of_pos_left _ (show 0 < L by have := hL.1; omega)))
  exact ⟨hsub.trans hΛ,hL.pristine hν (by positivity) hΛ hq hclean
    fun z hz => mem_region.mp (frame_outside _ _ ((mem_observedSites _ _ _).mp hz))⟩

def timeSquare (q : ↥Λ → ℝ) (a : ↥Λ) (T Y : Finset ↥Λ) (m : ℝ) :=
  ∑ b ∈ T, total G q a b (fun r => ENNReal.ofReal (unitTime Y m r ^ 2))

theorem frame_bound (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {T Y : Finset ↥Λ} {o i},
      (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 → frame o i ⊆ Λ →
      Pristine ν q (observedSites Λ (frame o i)) →
      points T ⊆ frame o i → points Y ⊆ frame o i → ∀ a : ↥Λ,
      timeSquare q a T Y (duration ν ρ i) ≤ ENNReal.ofReal
        (C * ∑ b ∈ observedSites Λ (frame o i), response (freeGraph betaChi_pos.le Λ) q a b) := by
  obtain ⟨K,hK,he⟩ := powers hν hρ hρ' 5 2
  refine ⟨K,hK,?_⟩
  intro V p B Z u j h0 hp hu hV hi ht hy a
  exact he h0 hp hu hi (lifted_points hV)
    (fun b hb => (mem_observedSites _ _ _).mpr (ht ((points_in B).mpr hb)))
    (fun z hz => (mem_observedSites _ _ _).mpr (hy ((points_in Z).mpr hz))) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end

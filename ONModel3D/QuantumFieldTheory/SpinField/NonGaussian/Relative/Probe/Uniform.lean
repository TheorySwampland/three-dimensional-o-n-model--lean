module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Enclosure

/-! Uniform second time bound for endpoints in the given neighborhood. An exhaustion may satisfy the clean block and all face estimates simultaneously. -/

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

def Second (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C : ℝ) (o : Site) (i : ℕ)
    (Λ : Finset Site) : Prop :=
  ∀ (a : ↥Λ) (T Y : Finset ↥Λ), a.val ∈ region o (8*2^i) → points T ⊆ region o (8*2^i) →
    points Y ⊆ region o (8*2^i) →
      timeSquare 1 a T Y (duration ν ρ i) ≤ ENNReal.ofReal (C * boxSum ν (2^i))

theorem second_uniform (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ o i, ∀ᶠ Λ : Finset Site in atTop, Second ν ρ C o i Λ := by
  obtain ⟨B,hB,hb⟩ := shrink hν
  obtain ⟨M,hM,hm⟩ := frame_bound hν hρ hρ'
  have hs := slidingConstant_pos
  refine ⟨M * (slidingConstant * 32^2),by positivity,fun u n => ?_⟩
  filter_upwards [eventually_ge_atTop (region u (B*(16*2^n))),
    eventually_ge_atTop ({0} : Finset Site)] with V hv h0
  have hsub := frame_inside u n
  obtain ⟨hD,hpr⟩ := frame_lower hν (L := B) ⟨hB,hb⟩ (o := u) (i := n)
    hv zero_le_one (fun _ _ => rfl)
  intro a T Y ha ht hy
  have hh := hm (h0 (Finset.mem_singleton_self _)) zero_le_one le_rfl
    hD hpr (ht.trans hsub) (hy.trans hsub) a
  rw [mul_assoc M]
  exact hh.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (frame_row hν le_rfl (hsub ha)) hM.le))

theorem faces_uniform (hν : IsFreeBoundaryState betaChi ν) (hL : 16 ≤ L)
    (hx : x ∈ region o (8*r)) (hv : V ⊆ region o (8*r)) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ a b : ↥Λ, a.val = x → b.val ∈ V →
      ∀ e : Side, through (freeGraph betaChi_pos.le Λ) (observedSites Λ (face o (L*r) e)) a b ≤
        ENNReal.ofReal (2*axial ν (L*r)) := by
  have hd : 2*(8*r) ≤ L*r := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right r hL
  have hh := (eventually_all_finset V).mpr fun y hy => eventually_all.mpr
    (eventually_face hν (mem_region.mp hx) (mem_region.mp (hv hy)) hd)
  exact hh.mono fun _ h a b ea eb e => h b.val eb e a b ea rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Move
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Bound

/-! High moments of the time in a small cell for a path between two arbitrary sites of a large cell. The bound is linear in the leg to the small cell and has the power of the small time unit, so its sum over all small cells vanishes with their size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Relative Bridge.Arm
open Prediction (observedSites mem_observedSites)
open Relative.Probe (frame lifted_points)
open Marks (dose powerTime ensemble)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ η : ℝ}

/-- One moment order which beats the number of small cells, with its bound for every endpoint. -/
theorem grain (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ (m : ℕ) (C : ℝ), 2 ≤ m ∧ 3 < (3-ρ)*m ∧ 0 < C ∧
    ∀ {Λ : Finset Site} {D : Finset ↥Λ} {o o' : Site} {i i' : ℕ}, (0:Site) ∈ Λ →
      Pristine ν (1 : ↥Λ → ℝ) D → points D = block o i → block o' i' ⊆ block o i → ∀ a, ∀ b ∈ D,
        Marked.total (freeGraph betaChi_pos.le Λ) 1 a b (fun r =>
          ENNReal.ofReal (Marked.stay (observedSites Λ (block o' i')) r^m)) ≤
          ENNReal.ofReal (C*Relative.scale ν ρ m i'*∑ x ∈ observedSites Λ (block o' i'),
            response (freeGraph betaChi_pos.le Λ) 1 a x) := by
  obtain ⟨m,hm,hm',_,hg⟩ := NearLeg.exists_order hρ' 3
  obtain ⟨n,hn,hn'⟩ := exists_stride (ρ := ρ) (m := m) (sub_pos.mpr hg)
  obtain ⟨s⟩ := parameter hν hρ hρ' m n
  obtain ⟨C,hC⟩ := exists_ratio hν hn' (s.k+2) (3*s.coefficient)
  have hC₀ := hC.pos
  refine ⟨m,C*(8*C),by omega,hg,by positivity,?_⟩
  intro Λ D o o' i i' h0 h he hb a b hbD
  let G := freeGraph betaChi_pos.le Λ
  have hq : (0 : ↥Λ → ℝ) ≤ 1 := zero_le_one
  let μ := Relative.family G 1 a (retract h0)
  let _ : ∀ t, IsFiniteMeasure (μ t) := fun t => Marked.law_finite _ _ _ hq
  have hA : block o' i' ⊆ points D := by rwa [he]
  have hsub : block o' i' ⊆ Λ := fun x hx => points_mem (hA hx)
  have hrates := s.rates hν hρ (h.flow hq le_rfl h0 a) (h.interior hν le_rfl h0) hm
  have hfirst := hrates.first hν hρ' hC (by omega) hn
  have hbt : b.val ∈ points D := Finset.mem_image_of_mem _ hbD
  have hp := (hrates (8*C) (by linarith only [hC₀]) hfirst b.val hbt).iterate hC (by omega) hn (by positivity) hA
  have hret : retract h0 b.val = b := Subtype.ext (retract_val h0 b.property)
  have hμ : μ b.val = Marked.law G 1 a b := by
    change Marked.law G 1 a (retract h0 b.val) = _
    rw [hret]
  rw [show Relative.family (freeGraph betaChi_pos.le Λ) 1 a (retract h0) b.val = Marked.law G 1 a b
    from hμ] at hp
  rw [total_power hq le_rfl h0,lifted_points hsub]
  refine ENNReal.ofReal_le_ofReal (hp.trans_eq ?_)
  congr 1
  have hs := points_sum h0 (observedSites Λ (block o' i')) (fun t => response G 1 a t)
  rw [lifted_points hsub] at hs
  rw [← hs]
  exact Finset.sum_congr rfl fun x _ => Marked.law_real _ _ _ hq

/-- The time unit of a smaller cell is a power below the time unit of the cell. -/
theorem duration_shrink (i j : ℕ) :
    ((2:ℝ)^j)^(3-ρ)*duration ν ρ i ≤ duration ν ρ (i+j) := by
  rw [duration_eq,duration_eq,pow_add,Real.mul_rpow (by positivity) (by positivity)]
  have := NearLeg.budget_mono ν ρ (Nat.le_add_right i j)
  calc _ = ((2:ℝ)^i)^(3-ρ)*((2:ℝ)^j)^(3-ρ)*NearLeg.budget ν ρ i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end

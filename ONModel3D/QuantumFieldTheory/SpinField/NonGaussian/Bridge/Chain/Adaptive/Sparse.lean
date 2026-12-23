module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Move
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Bound

/-! High moments of the time in a small cell of an intact block, for weakened radii and an arbitrary start. The bound is linear in the leg from the start to the cell and has the power of the small time unit, so the sum over all cells vanishes with their size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Relative Bridge.Arm
open Prediction (observedSites mem_observedSites)
open Relative.Probe (frame lifted_points)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

/-- Arbitrarily high moments of the time in one cell, for every start and every end in the block. -/
theorem sparse (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (K : ℕ) :
    ∃ (m : ℕ) (C : ℝ), K ≤ m ∧ 2 ≤ m ∧ 3 < (3-ρ)*m ∧ 0 < C ∧
    ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {D : Finset ↥Λ} {o o' : Site} {i i' : ℕ}, (0:Site) ∈ Λ →
      0 ≤ q → q ≤ 1 → Pristine ν q D → points D = block o i → block o' i' ⊆ block o i → ∀ a, ∀ b ∈ D,
        Marked.total (freeGraph betaChi_pos.le Λ) q a b (fun r =>
          ENNReal.ofReal (Marked.stay (observedSites Λ (block o' i')) r^m)) ≤
          ENNReal.ofReal (C*Relative.scale ν ρ m i'*∑ x ∈ observedSites Λ (block o' i'),
            response (freeGraph betaChi_pos.le Λ) q a x) := by
  obtain ⟨m,hm,hm',_,hg⟩ := NearLeg.exists_order hρ' (max 3 K)
  obtain ⟨n,hn,hn'⟩ := exists_stride (ρ := ρ) (m := m) (sub_pos.mpr hg)
  obtain ⟨s⟩ := parameter hν hρ hρ' m n
  obtain ⟨C,hC⟩ := exists_ratio hν hn' (s.k+2) (3*s.coefficient)
  have hC₀ := hC.pos
  refine ⟨m,C*(8*C),by omega,by omega,hg,by positivity,?_⟩
  intro Λ q D o o' i i' h0 hq hu h he hb a b hbD
  let G := freeGraph betaChi_pos.le Λ
  let μ := Relative.family G q a (retract h0)
  let _ : ∀ t, IsFiniteMeasure (μ t) := fun t => Marked.law_finite _ _ _ hq
  have hA : block o' i' ⊆ points D := by rwa [he]
  have hsub : block o' i' ⊆ Λ := fun x hx => points_mem (hA hx)
  have hrates := s.rates hν hρ (h.flow hq hu h0 a) (h.interior hν hu h0) hm
  have hfirst := hrates.first hν hρ' hC (by omega) hn
  have hbt : b.val ∈ points D := Finset.mem_image_of_mem _ hbD
  have hp := (hrates (8*C) (by linarith only [hC₀]) hfirst b.val hbt).iterate hC (by omega) hn (by positivity) hA
  have hret : retract h0 b.val = b := Subtype.ext (retract_val h0 b.property)
  have hμ : μ b.val = Marked.law G q a b := by
    change Marked.law G q a (retract h0 b.val) = _
    rw [hret]
  rw [show Relative.family (freeGraph betaChi_pos.le Λ) q a (retract h0) b.val = Marked.law G q a b
    from hμ] at hp
  rw [total_power hq hu h0,lifted_points hsub]
  refine ENNReal.ofReal_le_ofReal (hp.trans_eq ?_)
  congr 1
  have hs := points_sum h0 (observedSites Λ (block o' i')) (fun t => response G q a t)
  rw [lifted_points hsub] at hs
  rw [← hs]
  exact Finset.sum_congr rfl fun x _ => Marked.law_real _ _ _ hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end

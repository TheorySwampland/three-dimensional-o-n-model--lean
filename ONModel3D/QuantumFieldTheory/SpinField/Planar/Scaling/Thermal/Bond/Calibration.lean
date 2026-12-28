module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Cluster

/-! The normalized true heat bond and the intrinsic projection norm have
unit ratio on all integers. Only the origin direction needs to be
identified on magnetic subsequences, before taking any full limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {L : Line Q} {s : Set ℝ}

theorem Realizes.calibration (h : Realizes ν hS f hup L)
    (hν : IsFreeBoundaryState betaChi ν) (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) :
    Tendsto (fun i => Unit.p ν (u i) / D ν (u i)) atTop (𝓝 1) := by
  obtain ⟨c,hs,hn⟩ := h 1 zero_lt_one
  have he (i : ℕ) : c i * c i = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have ht := hn.inner hc (hn.shift hν (invariant hν hS hc))
  simp only [map_smul, moveBy_near, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, he, one_mul, L.calibrated] at ht
  have hp : Tendsto (fun i => (Unit.p ν (u i) / D ν (width 1 (u i))) ^ 2) atTop
      (𝓝 (⟪L.sphere 1, L.sphere 4⟫_ℝ ^ 2)) := by
    refine ht.congr' ?_
    filter_upwards [hu.eventually_gt_atTop 8] with i hi
    have hh : (8 : ℝ) < 1 * (u i : ℝ) := by rw [one_mul]; exact_mod_cast hi
    simpa only [index, one_mul, Nat.floor_natCast] using near_far hν hh
  have h₄ : (1 : ℝ) ≤ 4 := by norm_num
  have hd := h.nested hν hc zero_lt_one h₄
  have he : ∀ n : ℕ, width (4*1) n = n := by intro n; unfold width; ring
  simp only [he] at hd
  have hs := hp.sqrt
  simp only [Real.sqrt_sq (div_nonneg (Unit.p_nonneg ν _) (D_pos hν _).le),
    Real.sqrt_sq (L.positive h₄).le] at hs
  have hr := hs.div hd (L.positive h₄).ne'
  rw [div_self (L.positive h₄).ne'] at hr
  exact hr.congr fun i => div_div_div_cancel_right₀ (D_pos hν _).ne' _ _

/-- Each realization of a magnetic cluster law selects a continuum
line. The admissible set concerns only its radial spectrum. -/
def Predicts (ν : State) (hS : IsRawField S) (f : RealTest) (s : Set ℝ) : Prop :=
  ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u →
    HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
    ∃ L : Line Q, Realizes ν hS f hup L ∧ ∀ e, L.Dimension e → e ∈ s

theorem Predicts.calibration (h : Predicts ν hS f s) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : Tendsto (fun n : ℕ => Unit.p ν n / D ν n) atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun v hv => ?_
  obtain ⟨w,_,hw⟩ := strictMono_subseq_of_tendsto_atTop hv
  have hs : StrictMono (fun n : ℕ => n + 1) := strictMono_id.add_const 1
  have hp (i : ℕ) : 0 < v (w (i+1)) := Nat.zero_lt_of_lt (hw (Nat.succ_pos i))
  obtain ⟨k,Q,hk,hc,_⟩ := probe_extract hν hS hf (vanishing_reciprocal (hw.comp hs) hp)
  have hmono := (hw.comp hs).comp hk
  obtain ⟨L,hL,_⟩ := h _ (fun i => hp (k i)) Q hmono hc
  exact ⟨fun i => w (k i + 1), hL.calibration hν hmono.tendsto_atTop hc.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end

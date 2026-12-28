module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Ball

/-! Every divergent sequence has a further sequence where the
unit-radius projection has a common bounded magnetic approximation.
A varying sign changes the approximant but preserves its amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response

open Critical Filter MeasureTheory Bond
open Prediction (Probe normalized)
open Stress.Fixed (IsBoundedObservable gibbsAverage)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : State} {n : ℕ} {ε : ℝ} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}
  {Q : FieldLaw 2} {L : Line Q} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}

theorem along (hν : IsFreeBoundaryState betaChi ν) (he : 0 < ε)
    (hu : StrictMono u) (h : Realizes ν hS f hup L)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) :
    ∃ F : Bond.Test, ∀ᶠ i : ℕ in atTop, ∃ Z : Probe, IsBoundedObservable Z ∧
      (∀ σ, |Z σ| ≤ ‖F‖) ∧
      (∫ σ, (gibbsAverage (ball (u i)) (normalized ν (u i)) σ - Z σ) ^ 2 ∂ν.toMeasure) ≤ ε ^ 2 := by
  have hc : Tendsto (fun i => Bond.D ν (u i) / Unit.p ν (u i)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using
      (h.calibration hν hu.tendsto_atTop hl).inv₀ one_ne_zero
  obtain ⟨c,hs,hc'⟩ := h 4 (by norm_num)
  obtain ⟨F,_,hF⟩ := hc'.smul hl hc ε he
  refine ⟨F, ?_⟩
  filter_upwards [hF] with i hi
  have hw : width 4 (u i) = (u i : ℝ) := by unfold width; ring
  rw [Bond.near, Bond.direction, hw, smul_comm _ (c i), smul_smul (Bond.D ν _ / _),
    div_eq_mul_inv, mul_comm (Bond.D ν _), mul_assoc,
    mul_inv_cancel₀ (D_pos hν _).ne', mul_one] at hi
  exact bounded_witness (hs i) _ _ hi

theorem recover (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (he : 0 < ε) :
    ∃ M ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ Z : Probe, IsBoundedObservable Z ∧
      (∀ σ, |Z σ| ≤ M) ∧
      (∫ σ, (gibbsAverage (ball n) (normalized ν n) σ - Z σ) ^ 2 ∂ν.toMeasure) ≤ ε ^ 2 := by
  by_contra hh
  let Good (M : ℝ) (n : ℕ) := ∃ Z : Probe, IsBoundedObservable Z ∧ (∀ σ, |Z σ| ≤ M) ∧
    (∫ σ, (gibbsAverage (ball n) (normalized ν n) σ - Z σ) ^ 2 ∂ν.toMeasure) ≤ ε ^ 2
  have bad (i : ℕ) : ∃ n : ℕ, i+1 ≤ n ∧ ¬ Good i n := by
    have hbad : ∃ᶠ n : ℕ in atTop, ¬ Good i n :=
      not_eventually.mp fun h' => hh ⟨i,by positivity,h'⟩
    exact frequently_atTop.mp hbad (i+1)
  choose n hn hbad using bad
  have hn' : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hn i)) tendsto_id
  obtain ⟨j,hj,hj'⟩ := strictMono_subseq_of_tendsto_atTop hn'
  have hpos (i : ℕ) : 0 < n (j i) := (Nat.succ_pos _).trans_le (hn _)
  obtain ⟨k,Q,hk,hk',_⟩ := probe_extract hν hS hf (vanishing_reciprocal hj' hpos)
  obtain ⟨w,_,_,_,hw,_,_,hr⟩ :=
    h.extract hν (hj'.comp hk) (hup := fun i => hpos (k i)) hk'
  obtain ⟨F,hF⟩ := along hν he ((hj'.comp hk).comp hw) hr (hk'.1.comp hw.tendsto_atTop)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ((hj.comp hk).comp hw).tendsto_atTop
  obtain ⟨i,⟨Z,hZ,hb,hc⟩,hi⟩ := (hF.and (ht.eventually_ge_atTop ‖F‖)).exists
  exact hbad (j (k (w i))) ⟨Z,hZ,fun σ => (hb σ).trans hi,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response

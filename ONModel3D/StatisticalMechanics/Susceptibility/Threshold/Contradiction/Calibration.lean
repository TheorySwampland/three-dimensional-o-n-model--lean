module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Normalize
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Raw
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Profile

/-! Calibration by the selected positive reference pair. The center
drops out of the covariance. Only the raw mean and the ordinary
two-point lower bound are used to control the change of units. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction

open Filter PhaseDiagram Synchronous Determinant Direction QuantumFieldTheory.SpinField
open Critical Planar.Scaling
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi axial_pos)

variable {S : LatticeFamily} {f : RealTest} {F : ℕ → Determinant.Frame} {N : ℕ → ℕ} {t : ℕ}

private theorem calibrated_window (hd : Small.Density betaChi) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) {T : ℕ} (hT : 0 < T) (hs : Scale betaChi F N)
    (hH : ∀ᶠ i in atTop, 0 < (F i).H)
    (he : ∀ᶠ i in atTop, (F i).H = cov (XY.freeState betaChi)
      (Orbit.window (XY.freeState betaChi) hS f (Nat.mul_pos hT (hN i))) (F i).Y) :
    Calibrated betaChi F := by
  classical
  obtain ⟨K,hK,hsep,hk⟩ := support hT
  obtain ⟨c,hc,hm⟩ := region_lower hK hd hs
  obtain ⟨C,hC⟩ := raw_bound free_at_chi hS hf
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hm.and (hH.and (he.and (hs.sites.and hs.unit))))
  have hw (i : ℕ) (hi : n ≤ i) :
      ∃ (P : Sample) (d : ℝ), (∀ j, P.p j ∈ K) ∧ |d| ≤ C / c ∧
        (F i).H = cov (XY.freeState betaChi) (Direction.reference (F i) P d 0) (F i).Y := by
    obtain ⟨hl,hpos,heq,hsite,ha⟩ := hn i hi
    let a := reciprocal (T*N i) (Nat.mul_pos hT (hN i))
    let z := probeUnit (XY.freeState betaChi) S f
    have ha' := ha.trans_ne (axial_pos free_at_chi _).ne'
    exact normalize (labels a) (place (N i)) (amount (F i) z a) hc hl (hk _ (hN i))
      (fun _ _ => amount_nonneg ..) (expansion hS z a _ ha' (hN i) hsite) hpos
      (heq.trans (window_cov _ hS f (Nat.mul_pos hT (hN i)) _))
      (hC (Nat.mul_pos hT (hN i)))
  obtain ⟨P₀,_,_⟩ := hw n le_rfl
  let _ : Nonempty Sample := ⟨P₀⟩
  choose! P d hh using hw
  refine ⟨P,d,fun _ => 0,K,C/c,hK,hsep,?_⟩
  filter_upwards [eventually_ge_atTop n,hH] with i hi hpos
  exact ⟨(hh i hi).1,(hh i hi).2.1,hpos,(hh i hi).2.2⟩

theorem calibrated {R : ℕ → ℕ}
    (hd : Small.Density betaChi) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) (hR : ∀ i, R i = 4 * N i) (ht : 2 ≤ t)
    (hs : Scale betaChi F R) (hH : ∀ᶠ i in atTop, 0 < (F i).H)
    (he : ∀ᶠ i in atTop, (F i).H = cov (XY.freeState betaChi)
      (Orbit.reading (XY.freeState betaChi) hS f hN i t) (F i).Y) :
    Calibrated betaChi F := by
  have hr (i) : 0 < R i := by rw [hR]; exact Nat.mul_pos (by decide) (hN i)
  have hT : 0 < (2:ℕ)^(t-2) := by positivity
  refine calibrated_window hd hS hf hr hT hs hH ?_
  filter_upwards [he] with i hi
  refine hi.trans (congrArg (fun V => cov (XY.freeState betaChi) V (F i).Y) ?_)
  have hw : 2^t * N i = 2^(t-2) * R i := by
    rw [hR,← mul_assoc,show (4:ℕ) = 2^2 by decide,← pow_add,Nat.sub_add_cancel ht]
  have hwin {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a = b) :
      Orbit.window (XY.freeState betaChi) hS f ha = Orbit.window (XY.freeState betaChi) hS f hb := by
    subst b
    rfl
  exact hwin (Nat.mul_pos (pow_pos (by decide : 0 < (2:ℕ)) t) (hN i)) (Nat.mul_pos hT (hr i)) hw

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction

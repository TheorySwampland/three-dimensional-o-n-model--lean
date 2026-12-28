module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit

/-! At every sufficiently large scale in the mass window, the
pair of independent free bridges has an event of positive mass on
which all its common sites lie in the prescribed interior region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Critical Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Record.Contact
open scoped ENNReal

variable {ε c D K : ℝ} {N L B k j i : ℕ} {V : Annulus}

private theorem retained (b : Band) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hroot : Roots D K L)
    (hB : L + 8 ≤ B) (hA : (V.C:ℝ) + 1 ≤ V.A - V.a)
    (hC : 2 ≤ V.C) (hk : 3 * B ≤ 2^k) (hε : 0 < ε)
    (hf : farConstant / V.C ≤ ε / 48) (hn : nearConstant c K B / 2^k ≤ ε / 48)
    (ha : 2 * V.a * 2^(i+k) ≤ (↑(B * 2^i : ℕ) : ℝ))
    (hw : (2 : ℝ)^(i+k) * m b ≤ D)
    (hg : ε ≤ NonGaussian.Charge.gap (XY.freeState b) (2^(i+k))) :
    ∀ᶠ N in atTop, coefficient ε * g b (i+k)^2 ≤
      mean (nonneg b) (i+k) (crossing V (i+k) (N := N)) := by
  have hj := dyadic_mono (in_band b.property) (Nat.le_add_right i k) hw
  have hp := positive_full b (i+k)
  have hsum := (sumWeight_limit b (i+k)).eventually_lt_const
    (show full b (i+k) < 2 * full b (i+k) by linarith only [hp])
  filter_upwards [hroot b b.property i hj,far_cost b (i+k) hC,
    eventually_ge_atTop (2^(i+k)+10*(B*2^i)), hsum, meet_lower b (i+k) hε hg]
    with N hroot' hfar hN hmass hmeet
  have ht : 0 ≤ ε / 48 * full b (i+k) := by positivity
  have hnear (z) (hz : z ∈ box (2^(i+k))) :
      one (nonneg b) (i+k) (touches (N := N) (B*2^i) z) ≤
        ENNReal.ofReal (ε / 48 * full b (i+k)) :=
    (near_cost b hd hc hK hL hB hk hw hroot' hN z hz).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn hp.le))
  have hu := retain_bound (nonneg b) hA ha ht
    (hfar.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hf hp.le))) hnear
  refine normalized b hε ?_
  linarith only [hmeet,hu,mul_le_mul_of_nonneg_right hmass.le ht]

/-- The constants are chosen before the row, before its radius,
and before taking the free volume to infinity. -/
theorem uniform_of_gap (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hroot : Roots D K L) (hg : WindowGap D) :
    ∃ (V : Annulus) (d : ℝ), 0 < V.a ∧ 0 < d ∧ ∀ b : Band, ∀ j ≥ V.L,
      (2 : ℝ)^j * m b ≤ D → ∀ᶠ N in atTop,
        d * g b j ^ 2 ≤ mean (nonneg b) j (crossing V j (N := N)) := by
  obtain ⟨ε,hε,he⟩ := hg
  obtain ⟨J,hj⟩ := eventually_atTop.mp he
  obtain ⟨V,k,hJ,hk,ha,hA,hC,hb,hf,hn,hm⟩ := parameter c K J (L+8) (by omega) hε
  refine ⟨V,coefficient ε,ha,coefficient_pos hε,?_⟩
  intro b j ht hw
  obtain ⟨i,hi⟩ : ∃ i, j = i+k := ⟨j-k,by omega⟩
  subst j
  exact retained b hd hc hL hK hroot le_rfl hA hC hb hε hf hn (hm i) hw
    (hj _ (hJ.trans ht) b hw)

/-- Remove the charge-gap hypothesis using the actual axial density
at each radius and the upper bound on the critical twist. -/
theorem uniform (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hroot : Roots D K L) :
    ∃ (V : Annulus) (d : ℝ), 0 < V.a ∧ 0 < d ∧ ∀ b : Band, ∀ j ≥ V.L,
      (2 : ℝ)^j * m b ≤ D → ∀ᶠ N in atTop,
        d * g b j ^ 2 ≤ mean (nonneg b) j (crossing V j (N := N)) :=
  uniform_of_gap hd hc hL hK hroot (hd.windowGap hc ht)

/-- The ordinary meeting estimate used by the linear comparison. -/
theorem contact (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hroot : Roots D K L) :
    ∃ (C J : ℕ) (a A M : ℝ), 0 < a ∧ 0 < M ∧
      ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ j : ℕ,
        J ≤ j → (2 : ℝ)^j * m β ≤ D → ∀ᶠ N in atTop,
          g β j ^ 2 ≤ M * mean (in_band hb).1.le j (meeting (N := N) C a A j) := by
  obtain ⟨V,d,ha,hp,he⟩ := uniform ht hd hc hL hK hroot
  refine ⟨V.C,V.L,V.a,V.A,d⁻¹,ha,inv_pos.mpr hp,?_⟩
  intro β hb j hj hw
  filter_upwards [he ⟨β,hb⟩ j hj hw] with N hn
  exact (le_inv_mul_iff₀ hp).mpr
    (hn.trans (mean_le _ _ ⟨1,meeting_one V j⟩ (crossing_le V j)))

/-- At the critical temperature this is the input with every
intersection subject to the same endpoint margins. -/
theorem critical (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hroot : Roots D K L) (hD : 0 ≤ D)
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (V : Annulus) (d : ℝ), 0 < d ∧ InteriorMass ν V d := by
  have hp := NonGaussian.Threshold.betaChi_pos
  rw [free_unique hν (XY.freeState_free hp.le)]
  let b : Band := ⟨betaChi,half_le_self hp.le,le_rfl⟩
  obtain ⟨V,d,_,hpos,he⟩ := uniform ht hd hc hL hK hroot
  refine ⟨V,d,hpos,fun j hj => ?_⟩
  have hm : (2 : ℝ)^j * m b ≤ D := by
    change _ * m betaChi ≤ _
    rwa [m_betaChi,mul_zero]
  refine ((he b j hj hm).mono fun N hn => ?_).frequently
  exact (le_div_iff₀ (sq_pos_of_pos (free_axial_pos hp (2^j)))).mpr hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

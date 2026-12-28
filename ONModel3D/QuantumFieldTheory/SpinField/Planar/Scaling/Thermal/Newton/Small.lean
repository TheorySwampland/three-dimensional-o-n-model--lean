module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Small.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit

/-! A single positive sharp-box gap pays for a uniform macroscopic
meeting with all common sites away from the four endpoints. The
temperature and the surrounding scales require no extra estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Small

open Critical Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Record.Contact Newton.Contact
open scoped ENNReal

variable {ε c D : ℝ} {V : Annulus} {i k : ℕ}

private theorem retain (b : Band) (hε : 0 < ε) (hC : 2 ≤ V.C)
    (hA : (V.C:ℝ) + 1 ≤ V.A - V.a) (hk : 1 ≤ k)
    (hf : farConstant / V.C ≤ ε / 48) (hn : price / 2^k ≤ ε / 48)
    (ha : 2 * V.a * 2^(i+5*k) ≤ ((2^i : ℕ) : ℝ))
    (hg : ε ≤ NonGaussian.Charge.gap (XY.freeState b) (2^(i+5*k))) :
    ∀ᶠ N in atTop, coefficient ε * g b (i+5*k)^2 ≤
      mean (nonneg b) (i+5*k) (crossing V (i+5*k) (N := N)) := by
  have hp := positive_full b (i+5*k)
  have hsum := (sumWeight_limit b (i+5*k)).eventually_lt_const
    (show full b (i+5*k) < 2 * full b (i+5*k) by linarith only [hp])
  have hcost := (eventually_all_finset (box (2^(i+5*k)))).mpr fun z _ => cost b i k z hk
  filter_upwards [far_cost b (i+5*k) hC,hcost,hsum,meet_lower b (i+5*k) hε hg]
    with N hfar hnear hmass hmeet
  have ht : 0 ≤ ε / 48 * full b (i+5*k) := by positivity
  have hu := retain_bound (nonneg b) hA ha ht
    (hfar.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hf hp.le)))
    (fun z hz => (hnear z hz).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn hp.le)))
  refine normalized b hε ?_
  linarith only [hmeet,hu,mul_le_mul_of_nonneg_right hmass.le ht]

/-- Every radius with positive gap works independently. The lower
cutoff and the relative margins can also meet prescribed demands. -/
theorem fixed (hε : 0 < ε) (J : ℕ) :
    ∃ (V : Annulus) (d : ℝ), J ≤ V.L ∧ 0 < V.a ∧ 0 < d ∧ ∀ b : Band, ∀ j ≥ V.L,
      ε ≤ NonGaussian.Charge.gap (XY.freeState b) (2^j) → ∀ᶠ N in atTop,
        d * g b j ^ 2 ≤ mean (nonneg b) j (crossing V j (N := N)) := by
  have he : 0 < ε / 48 := by positivity
  obtain ⟨C,hC⟩ := exists_nat_gt (max 2 (farConstant / (ε/48)))
  have hC' : 2 ≤ C := by exact_mod_cast ((le_max_left ..).trans hC.le : (2:ℝ) ≤ C)
  have hf : farConstant / C ≤ ε/48 :=
    (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' he).mp ((le_max_right ..).trans hC.le))
  obtain ⟨k,hk,hn⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
      (eventually_ge_atTop (price / (ε/48))))).exists
  have hn' : price / 2^k ≤ ε/48 := (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' he).mp hn)
  let a : ℝ := 1 / 2^(5*k+1)
  have ha : 0 < a := by unfold a; positivity
  have hm : 1 ≤ a * 2^max J (5*k+1) := by
    rw [show a = 1 / 2^(5*k+1) from rfl,div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact pow_le_pow_right₀ one_le_two (le_max_right ..)
  let W : Annulus := ⟨C,a,C+1+a,max J (5*k+1),hm⟩
  refine ⟨W,coefficient ε,le_max_left ..,ha,coefficient_pos hε,?_⟩
  intro b j hj hg
  have hle : 5*k+1 ≤ j := (le_max_right ..).trans hj
  obtain ⟨i,hi⟩ : ∃ i, j = i+5*k := ⟨j-5*k,by omega⟩
  subst j
  refine retain b hε hC' (add_sub_cancel_right ((C:ℝ)+1) a).symm.le hk hf hn' ?_ hg
  change 2 * a * 2^(i+5*k) ≤ _
  unfold a
  rw [Nat.cast_pow,Nat.cast_two,pow_add 2 i,pow_succ]
  exact le_of_eq (by field_simp)

theorem uniform (hg : WindowGap D) :
    ∃ (V : Annulus) (d : ℝ), 0 < V.a ∧ 0 < d ∧ ∀ b : Band, ∀ j ≥ V.L,
      (2 : ℝ)^j * m b ≤ D → ∀ᶠ N in atTop,
        d * g b j ^ 2 ≤ mean (nonneg b) j (crossing V j (N := N)) := by
  obtain ⟨ε,hε,he⟩ := hg
  obtain ⟨J,hj⟩ := eventually_atTop.mp he
  obtain ⟨W,d,hJ,ha,hp,hw⟩ := fixed hε J
  exact ⟨W,d,ha,hp,fun b j ht hm => hw b j ht (hj j (hJ.trans ht) b hm)⟩

/-- The ordinary meeting estimate used by the linear comparison. -/
theorem contact (hg : WindowGap D) :
    ∃ (C J : ℕ) (a A M : ℝ), 0 < a ∧ 0 < M ∧
      ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ j : ℕ,
        J ≤ j → (2 : ℝ)^j * m β ≤ D → ∀ᶠ N in atTop,
          g β j ^ 2 ≤ M * mean (in_band hb).1.le j (meeting (N := N) C a A j) := by
  obtain ⟨V,d,ha,hp,he⟩ := uniform hg
  refine ⟨V.C,V.L,V.a,V.A,d⁻¹,ha,inv_pos.mpr hp,?_⟩
  intro β hb j hj hw
  filter_upwards [he ⟨β,hb⟩ j hj hw] with N hn
  exact (le_inv_mul_iff₀ hp).mpr
    (hn.trans (mean_le _ _ ⟨1,meeting_one V j⟩ (crossing_le V j)))

/-- At the critical temperature this is the input with every
intersection subject to the same endpoint margins. -/
theorem critical (hg : WindowGap D) (hD : 0 ≤ D)
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (V : Annulus) (d : ℝ), 0 < d ∧ InteriorMass ν V d := by
  have hp := NonGaussian.Threshold.betaChi_pos
  rw [free_unique hν (XY.freeState_free hp.le)]
  let b : Band := ⟨betaChi,half_le_self hp.le,le_rfl⟩
  obtain ⟨V,d,_,hpos,he⟩ := uniform hg
  refine ⟨V,d,hpos,fun j hj => ?_⟩
  have hm : (2 : ℝ)^j * m b ≤ D := by
    change _ * m betaChi ≤ _
    rwa [m_betaChi,mul_zero]
  refine ((he b j hj hm).mono fun N hn => ?_).frequently
  exact (le_div_iff₀ (sq_pos_of_pos (free_axial_pos hp (2^j)))).mpr hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Small

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Moment

/-! Real coefficients on the parts of the magnetic window. The limits extend from positive coefficients by interpolation along the direction of the whole window. The readings are bounded by a fixed exponential in the number of chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Signed (Trial Sequence)
variable {J P : Type} [Fintype J] [DecidableEq J] [Fintype P] {ι : Type} {U : Ultrafilter ι}
  {A : ι → Trial J} {a b : J} {R : ℝ} {V X Y T : P → P → ℝ} {s : ∀ i, Windows (A i) P}

theorem along (s : ∀ i, Windows (A i) P) (d : P → ℝ) (k : ℕ) (S : Finset J)
    {G : ℝ → ℝ} (hG : Poly (2*k) G)
    (h : ∀ {m : ℝ} {t : P → ℝ}, 0 < m → (∀ p, m ≤ t p) → ∀ x, (t = fun p => d p + x) →
      Tendsto (fun i => Panel.mixed (A i).graph ((s i).blend t) k (A i).W S 1) U (𝓝 (G x))) :
    Tendsto (fun i => Panel.mixed (A i).graph ((s i).blend d) k (A i).W S 1) U (𝓝 (G 0)) := by
  have hz := limit_zero (f := (U : Filter ι)) (B := ∑ p, |d p|)
    (H := fun i x => Panel.mixed (A i).graph ((s i).blend d + x • (A i).w) k (A i).W S 1)
    (fun i => mixed_line (A i).graph _ _ k (A i).W S 1) hG fun x hx => by
      have ht := h (m := x - ∑ p, |d p|) (t := fun p => d p + x) (sub_pos.mpr hx)
        (fun p => by
          have := Finset.single_le_sum (f := fun q => |d q|) (fun q _ => abs_nonneg _)
            (Finset.mem_univ p)
          linarith only [this,neg_abs_le (d p)]) x rfl
      simpa only [Windows.blend_line] using ht
  simpa only [zero_smul,add_zero] using hz

section Limits
variable (h : Sequence A U) (hr : Reads U s a b R V X Y T) (d : P → ℝ) (k : ℕ)
include h hr

theorem signed_none :
    Tendsto (fun i => Panel.mixed (A i).graph ((s i).blend d) k (A i).W ∅ 1) U
      (𝓝 (quad V d ^ k)) := by
  have hg := (quad_poly V d).pow k
  rw [mul_comm] at hg
  simpa only [add_zero] using along s d k ∅ hg fun hm ht x hx => by
    simpa only [hx] using positive_none h hr hm ht k

theorem signed_left :
    Tendsto (fun i => Panel.mixed (A i).graph ((s i).blend d) k (A i).W {a} 1) U
      (𝓝 (single k (quad V d) (quad X d))) := by
  simpa only [add_zero] using along s d k {a} (single_poly k d) fun hm ht x hx => by
    simpa only [hx] using positive_left h hr hm ht k

theorem signed_both (hab : a ≠ b) :
    Tendsto (fun i => Panel.mixed (A i).graph ((s i).blend d) k (A i).W {a,b} 1) U
      (𝓝 (double R k (quad V d) (quad X d) (quad Y d) (quad T d))) := by
  simpa only [add_zero] using along s d k {a,b} (double_poly R k d) fun hm ht x hx => by
    simpa only [hx] using positive_both h hr hm ht hab k
end Limits

theorem Reads.swap (hr : Reads U s a b R V X Y T) : Reads U s b a R V Y X T :=
  ⟨by simpa only [Finset.pair_comm] using hr.vacuum,hr.plain,hr.right,hr.left,
    by simpa only [Finset.pair_comm] using hr.both⟩

/-- One exponential bounds every number of chains at once. -/
theorem uniform (h : Sequence A U) (S : Finset J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in U, ∀ k, (A i).joint k S 1 ≤ K * (2^S.card*2)^k := by
  choose B hB using h.vacuum
  choose C hC using h.time
  refine ⟨∑ F ∈ S.powerset, (1+|C F.card|) * |B (S \ F)|,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hB,
    (Finset.eventually_all (Finset.range (S.card+1))).mpr fun m _ => hC m] with i hb hc k
  rw [(A i).joint_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun F hF => ?_
  have hF' := Finset.card_le_card (Finset.mem_powerset.mp hF)
  have hn : 0 ≤ (A i).remainder k F (S \ F) :=
    Marks.integral_nonneg _ _ _ fun _ _ hr => mul_nonneg (Marks.total_nonneg (A i).double _ hr)
      (sub_nonneg.mpr (Panel.background_mono _ (A i).double _ hr))
  have ht : (A i).moment k F ≤ (2^S.card*2)^k * (1+|C F.card|) := by
    refine (((A i).moment_bound k F).2.trans ((A i).time_bound k F.card)).trans ?_
    have h₁ := (hc F.card (Finset.mem_range.mpr (by omega))).trans (le_abs_self _)
    have h₂ : (2:ℝ)^F.card ≤ 2^S.card := pow_le_pow_right₀ (by norm_num) hF'
    have h₃ : 0 ≤ (A i).time 1 F.card := ((A i).moment_bound 1 F).1.trans ((A i).moment_bound 1 F).2
    gcongr
  refine (sub_le_self _ hn).trans ((mul_le_mul ht ((hb (S \ F)).trans (le_abs_self _))
    (Panel.background_nonneg _ (A i).double _ _) (by positivity)).trans_eq (by ring))

theorem dominated (h : Sequence A U) (s : ∀ i, Windows (A i) P) (d : P → ℝ) (S : Finset J) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 ≤ c ∧ ∀ᶠ i in U, ∀ k,
      |Panel.mixed (A i).graph ((s i).blend d) k (A i).W S 1| ≤ K * c^k := by
  obtain ⟨K,hK,hb⟩ := uniform h S
  let M := ∑ p, |d p|
  have hM (p : P) : |d p| ≤ M :=
    Finset.single_le_sum (f := fun q => |d q|) (fun q _ => abs_nonneg _) (Finset.mem_univ p)
  refine ⟨K,M^2*(2^S.card*2),hK,by positivity,hb.mono fun i hi k => ?_⟩
  refine (mixed_dominated (A i).graph ((s i).abs_blend hM) k (A i).double S zero_le_one).trans ?_
  rw [mixed_smul,pow_mul]
  exact (mul_le_mul_of_nonneg_left (hi k) (by positivity)).trans_eq (by rw [mul_pow]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end

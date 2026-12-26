module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Reply

/-! The single-step heat identity before the upward derivative expansion, onset/jump.md
(3). Both signs of the raw observation give positive kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory Table.Partition Table.Partition.Series

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K)

/-- The mixed moment containing one copy of the raw signal. -/
def rawPair (a b : Entry V) : ℝ := T.wide k.val ξ fun ω =>
  T.raw k ξ ω * (T.reading Q k.val ξ a ω * T.reading Q k.val ξ b ω)

/-- A positive table corresponding to one possible outcome of the raw report. -/
def positivePair (a b : Entry V) : ℝ := T.rawPair Q k ξ a b + T.pairTable Q k.val ξ a b

variable {Q}

theorem raw_double (hQ : ∀ x, Tame μ (Q x)) (a b : Entry V) :
    T.double Table.Partition.Pure (T.raw k ξ) (slots Q a b) k.val ξ univ = T.rawPair Q k ξ a b := by
  let f := slots Q a b
  let κ := Series.cut Table.Partition.Pure (cumul (T.mean k.val ξ) f)
  have h₁ : (fun ω => T.raw k ξ ω * (T.reading Q k.val ξ a ω * T.reading Q k.val ξ b ω)) =
      fun ω => ∑ S ∈ (univ : Finset (Joint a b)).powerset,
        expo (-κ) S * (T.raw k ξ ω * ∏ i ∈ univ \ S, f i ω) := by
    funext ω
    have h₂ : T.reading Q k.val ξ a ω * T.reading Q k.val ξ b ω =
        ∑ S ∈ (univ : Finset (Joint a b)).powerset, expo (-κ) S * ∏ i ∈ univ \ S, f i ω := by
      rw [reading,reading,third_mul_third,wick,mul_comm]
      exact Series.mul_apply _ _ _
    rw [h₂,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h₃ := T.wide_sum (univ : Finset (Joint a b)).powerset k.val ξ (fun S => expo (-κ) S)
    (F := fun S ω => T.raw k ξ ω * ∏ i ∈ univ \ S, f i ω)
    fun S _ => (T.tame_raw k ξ).mul (Tame.prod _ (tame_slots a b hQ))
  rw [rawPair,h₁,h₃,double,corrected]
  have h₄ : moments (T.mean k.val ξ) (fun _ => 1) (slots Q a b) = moment (T.mean k.val ξ) f := by
    ext B
    simp only [f,moments,moment,one_mul]
  rw [h₄]
  exact Series.mul_apply _ _ _

theorem kernel_signed (hQ : ∀ x, Tame μ (Q x)) {s : ℝ} (hs : |s| ≤ 1) :
    Schatten.Kernel fun a b => s * T.rawPair Q k ξ a b + T.pairTable Q k.val ξ a b := by
  let w (ω : Ω) := T.shadow k.val ξ ω * (s * T.raw k ξ ω + 1)
  have hw : Integrable w μ := (((Tame.const s).mul (T.tame_raw k ξ)).add
    (Tame.const 1)).integrable (T.shadow_integrable k.val ξ)
  have h₀ (ω : Ω) : 0 ≤ w ω := by
    have h : |s * T.raw k ξ ω| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by rw [one_mul]; exact T.raw_le k ξ ω)
    exact mul_nonneg (T.shadow_nonneg k.val ξ ω) (by linarith [(abs_le.mp h).1])
  have he : (fun a b => s * T.rawPair Q k ξ a b + T.pairTable Q k.val ξ a b) =
      fun a b => (∫ ω, w ω * (T.reading Q k.val ξ a ω * T.reading Q k.val ξ b ω) ∂μ) /
        T.mass k.val ξ := by
    funext a b
    have hf := (T.tame_reading hQ k.val ξ a).mul (T.tame_reading hQ k.val ξ b)
    refine (ratio_linear (T.shadow_integrable k.val ξ) ((T.tame_raw k ξ).mul hf)
      hf s (T.mass k.val ξ)).symm.trans ?_
    congr 2
    funext ω
    unfold w
    ring
  rw [he]
  exact Schatten.kernel_mean hw h₀ (T.mass_nonneg k.val ξ) (T.tame_reading hQ k.val ξ)

theorem kernel_positive (hQ : ∀ x, Tame μ (Q x)) :
    Schatten.Kernel (T.positivePair Q k ξ) := by
  unfold positivePair
  simpa only [one_mul] using T.kernel_signed k ξ hQ (s := 1) (by norm_num)

theorem kernel_difference (hQ : ∀ x, Tame μ (Q x)) :
    Schatten.Kernel fun a b => 2 * T.pairTable Q k.val ξ a b - T.positivePair Q k ξ a b := by
  refine Eq.mp (congrArg Schatten.Kernel ?_) (T.kernel_signed k ξ hQ (s := -1) (by norm_num))
  funext a b
  unfold positivePair
  ring

/-- The three parts of the numerator, with the subtraction on each side separately. -/
theorem heat_unexpanded (hQ : ∀ x, Tame μ (Q x)) (hm : T.mass k.val ξ ≠ 0) (a b : Entry V) :
    T.heat Q k ξ a b = (1 - T.drift k ξ ^ 2)⁻¹ *
      ((T.positivePair Q k ξ a b - (1 + T.drift k ξ) * T.pairTable Q k.val ξ a b) -
        (Pair.singles (T.reports Q k ξ) (T.pairSeries Q k ξ) a b +
          Pair.singles (T.reports Q k ξ) (T.pairSeries Q k ξ) b a)) := by
  rw [heatSeries_univ,div_eq_inv_mul]
  change _ * ((T.double Table.Partition.Pure (T.raw k ξ) (slots Q a b) k.val ξ -
    const (T.drift k ξ) * T.pairSeries Q k ξ a b -
    Series.cut Table.Partition.Pure (T.reports Q k ξ a b) * T.pairSeries Q k ξ a b : Series (Joint a b) ℝ) univ) = _
  rw [Series.sub_apply,Series.sub_apply,raw_double _ _ _ hQ,const_mul_apply,pairSeries_univ _ _ _ _ _ hQ,
    Pair.cut_eq (T.reports_empty Q hm a b),add_mul,Series.add_apply,Pair.low_single,
    Pair.low_right,turn_reports,turn_pair,positivePair]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end

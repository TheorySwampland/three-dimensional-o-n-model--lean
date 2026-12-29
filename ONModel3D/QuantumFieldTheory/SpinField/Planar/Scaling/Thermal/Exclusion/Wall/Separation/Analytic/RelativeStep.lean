module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.CenterLimit

/-! A moving letter can be read using its true central derivative.
The coefficient of that derivative is the ratio between the actual
integer displacement and the prescribed physical displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap

open Filter NonGaussian MeasureTheory
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (prediction_smul prediction_nonneg)
open Stress.Fixed.Construction.Displacement (central)
open QFTInfra.LatticeMaximalCorrelation (incr)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Y : ι → Probe} {p d : ℕ} {C : ℝ}

abbrev steps (l : Filter ι) := (𝓝[>] (0:ℝ)).curry l

def precise (N : ι → ℕ) (Y : ι → Probe) (i : ι) : Probe :=
  (N i:ℝ) • central 2 (Y i)

def ratio (N : ι → ℕ) (z : ℝ × ι) : ℝ :=
  (⌊z.1*N z.2⌋₊:ℝ)/(z.1*N z.2)

def error (N : ι → ℕ) (Y : ι → Probe) (z : ℝ × ι) : Probe :=
  defect 2 z.1 ⌊z.1*N z.2⌋₊ (Y z.2)

theorem ratio_le (hn : Tendsto N l atTop) :
    ∀ᶠ z in steps l, |ratio N z| ≤ 1 := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hh : 0 < u * N i := by positivity
  change |(⌊u*N i⌋₊:ℝ)/(u*N i)| ≤ 1
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one hh).mpr (Nat.floor_le hh.le)

theorem ratio_limit (hn : Tendsto N l atTop) :
    Tendsto (ratio N) (steps l) (𝓝 1) := by
  intro S hS
  change ∀ᶠ z in steps l, ratio N z ∈ S
  refine eventually_curry_iff.mpr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  have hh : Tendsto (fun i => (⌊u*N i⌋₊:ℝ)/N i) l (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  have he := hh.div_const u
  rw [div_self hu.ne'] at he
  filter_upwards [he.eventually (show ∀ᶠ x in 𝓝 (1:ℝ), x ∈ S from hS)] with i hi
  change (⌊u*N i⌋₊:ℝ) / N i / u ∈ S at hi
  change (⌊u*N i⌋₊:ℝ)/(u*N i) ∈ S
  rw [show (⌊u*N i⌋₊:ℝ)/(u*N i) = (⌊u*N i⌋₊:ℝ) / N i / u by field_simp]
  exact hi

theorem error_eq (N : ι → ℕ) (Y : ι → Probe) (z : ℝ × ι) :
    error N Y z = step z.1 (N z.2) 2 (Y z.2) -
      ratio N z • precise N Y z.2 := by
  have he : ratio N z * N z.2 = (⌊z.1*N z.2⌋₊:ℝ)/z.1 := by
    by_cases h : N z.2 = 0
    · simp [ratio,h]
    rw [ratio]
    field_simp
  rw [precise,smul_smul,he]
  rfl

private theorem higher (h : Widths l N p C Y) (hd : p ≤ d) :
    Widths l N d C Y := by
  intro s hs hu
  filter_upwards [h s hs hu] with i hi
  exact ⟨hi.1,hi.2.1,(mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hs.le hu hd) (prediction_nonneg ..)).trans hi.2.2⟩

theorem step_price (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (h : Walk.Priced l N Y) :
    Walk.Priced (steps l) (N ∘ Prod.snd) (fun z => step z.1 (N z.2) 2 (Y z.2)) := by
  obtain ⟨p,C,hC,hp⟩ := h
  have hs : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < id u := self_mem_nhdsWithin
  obtain ⟨K,hK,hk⟩ := hp.quotient ht hn hC hs ha 1
    (fun u i => [jump 2 ⌊u*N i⌋₊])
    (.of_forall fun u => .of_forall fun i => ⟨rfl,by simp [jump_mem]⟩)
  refine ⟨p+1,K,hK,?_⟩
  simpa only [step,jump,id_eq,pow_one,jumps] using! hk

theorem error_price (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (h : Walk.Priced l N Y) (he : Walk.Priced l N (precise N Y)) :
    Walk.Priced (steps l) (N ∘ Prod.snd) (error N Y) := by
  obtain ⟨p,A,hA,hp⟩ := step_price ht hn h
  obtain ⟨d,B,hB,hd⟩ := he.extend (𝓝[>] (0:ℝ))
  have hf : Widths (steps l) (N ∘ Prod.snd) d B
      (fun z => (-ratio N z) • precise N Y z.2) := by
    intro s hs hu
    filter_upwards [hd s hs hu,ratio_le hn] with z hz hq
    refine ⟨hz.1.smul _,fun _ _ h' => congrArg ((-ratio N z) * ·) (hz.2.1 h'),?_⟩
    rw [prediction_smul,abs_neg]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (prediction_nonneg ..) hq) (pow_nonneg hs.le _)).trans hz.2.2
  refine ⟨max p d,A+B,by positivity,?_⟩
  have hsum := (higher hp (le_max_left p d)).add (higher hf (le_max_right p d))
  simp only [neg_smul,← sub_eq_add_neg] at hsum
  rw [show error N Y = _ from funext (error_eq N Y)]
  exact hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap
end

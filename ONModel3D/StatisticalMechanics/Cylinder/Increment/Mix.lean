module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Bridge

/-! A quantitative contraction for the strictly positive transition kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

variable {m n : ℕ}

theorem contraction {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf' : ∫ x, f x ∂μ = 1) (hg' : ∫ x, g x ∂μ = 1)
    {a C : ℝ} (ha : ∀ x, a ≤ f x) (hC : ∀ x, |g x - 1| ≤ C) :
    |(∫ x, f x * g x ∂μ) - 1| ≤ (1-a) * C := by
  have hi := integrable_of_continuous μ hf
  have hj := integrable_of_continuous μ hg
  have he : (∫ x, f x * g x ∂μ) - 1 = ∫ x, (f x - a) * (g x - 1) ∂μ := by
    simp_rw [sub_mul, mul_sub, mul_one]
    have hfg : Integrable (fun x => f x * g x) μ := integrable_of_continuous μ (hf.mul hg)
    have hi' : Integrable (fun x => f x * g x - f x) μ := hfg.sub hi
    have hj' : Integrable (fun x => a * g x - a) μ := (hj.const_mul a).sub (integrable_const a)
    rw [integral_sub hi' hj',
      integral_sub hfg hi, integral_sub (hj.const_mul a) (integrable_const a),
      integral_const_mul, hf', hg']
    simp
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  have hu : (1-a) * C = ∫ x, (f x - a) * C ∂μ := by
    rw [integral_mul_const, integral_sub hi (integrable_const a), hf']
    simp
  rw [hu]
  refine integral_mono (integrable_of_continuous μ
    (((hf.sub continuous_const).mul (hg.sub continuous_const)).abs))
    ((hi.sub (integrable_const a)).mul_const C) fun x => ?_
  simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ha x))]
  exact mul_le_mul_of_nonneg_left (hC x) (sub_nonneg.mpr (ha x))

theorem range_bounds {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (∀ x, a ≤ f x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x - 1| ≤ C := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hd : Continuous fun x => |f x - 1| := (hc.sub continuous_const).abs
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hd.continuousOn
  exact ⟨min (f z) 1, lt_min (hp z) one_pos, min_le_right _ _,
    fun x => (min_le_left _ _).trans (hz (Set.mem_univ x)), |f w-1|, abs_nonneg _,
    fun x => hw (Set.mem_univ x)⟩

theorem mixing (N L : ℕ+) (β : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x y : Layer N L),
      |P N L β (n+1) x y - 1| ≤ q^n * C := by
  have := Vacuum.nonempty N L
  have hc := continuous_P N L β 1
  obtain ⟨a,ha,ha',hlo,C,hC,hhi⟩ := range_bounds hc (fun _ => P_pos _ _ _ _)
  refine ⟨1-a, sub_nonneg.mpr ha', sub_lt_self _ ha, C, hC, ?_⟩
  intro n
  induction n with
  | zero =>
    intro x y
    rw [pow_zero,one_mul]
    exact hhi (x,y)
  | succ n ih =>
    intro x y
    rw [show n+1+1 = 1+(n+1) by omega, P_add β Nat.one_pos (Nat.succ_pos n),pow_succ',mul_assoc]
    refine contraction (law N L β) ?_ ?_ (integral_P N L β Nat.one_pos x)
      (integral_P_left N L β (Nat.succ_pos n) y)
      (fun u => hlo (x,u)) (fun u => ih u y)
    · exact hc.comp (f := fun u : Layer N L => (x,u)) (continuous_const.prodMk continuous_id)
    · exact (continuous_P N L β (n+1)).comp
        (f := fun u : Layer N L => (u,y)) (continuous_id.prodMk continuous_const)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end

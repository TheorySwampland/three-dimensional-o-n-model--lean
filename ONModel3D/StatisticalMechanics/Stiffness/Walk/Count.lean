module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Dual
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The expected numbers of arrivals and the expected times of the path. The path
starts at each site of a finite set with the weight given by the speed. At
every site the arrivals weigh at most the total rate of the jumps into the site
times the number of sites, continuity/road.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set ProbabilityTheory
open Color
open Mark (Axes)
open Directional (adjacent adjacent_symm)
open scoped ENNReal

variable {N : ℕ+} {β α : ℝ} {E : Axes N} {x y : Site} {B : Finset Site} {A : Set (State N)}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {F : State N → ℝ≥0∞}

/-- One stay and the following jump. -/
def step (hβ : 0 ≤ β) (E : Axes N) : Kernel (State N) (State N) := jump hβ E ∘ₖ hold β E

theorem act_step (hβ : 0 ≤ β) (E : Axes N) (hF : Measurable F) (z : State N) :
    act (step hβ E) F z =
      act (hold β E) (fun w => ∑ y ∈ adjacent w.1, toss β E w.1 y w.2 * F (y, w.2)) z := by
  rw [step, act_comp _ _ hF]
  exact lintegral_congr fun w => lintegral_jump hβ E w hF

theorem act_hold_site (hβ : 0 ≤ β) (E : Axes N) (hF : Measurable F) (x : Site)
    (η : SpinConfiguration N) :
    act (hold β E) F (x, η) = ∫⁻ w, F (x, w.2) ∂hold β E (x, η) := by
  have h : Measurable fun w : State N => F (x, w.2) :=
    hF.comp (measurable_const.prodMk measurable_snd)
  rw [act, lintegral_hold hβ E _ hF, lintegral_hold hβ E _ h]

theorem act_step_one_le (hβ : 0 ≤ β) (E : Axes N) (z : State N) :
    act (step hβ E) (fun _ => 1) z ≤ 1 := by
  rw [act_step hβ E measurable_const]
  simp only [mul_one]
  exact lintegral_leave_le hβ E z

/-- The weight of a function at the starting points of the paths. -/
def mass (β α : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site)
    (F : State N → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x ∈ B, ∫⁻ η, ENNReal.ofReal (clock α E B η) * (ENNReal.ofReal (speed β E x η) * F (x, η))
    ∂(shade E ν).toMeasure

/-- The weight of a function with the total rates of the jumps into the sites. -/
def entry (β α : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site)
    (F : State N → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x ∈ B, ∫⁻ η, ENNReal.ofReal (clock α E B η) * (ENNReal.ofReal (inflow β E x η) * F (x, η))
    ∂(shade E ν).toMeasure

theorem speed_nonneg (hβ : 0 ≤ β) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    0 ≤ speed β E x η :=
  mul_nonneg (magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x)
    (magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x)

theorem inflow_nonneg (hβ : 0 ≤ β) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    0 ≤ inflow β E x η :=
  mul_nonneg (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) x)
    (pressure_nonneg hβ (amplitude_nonneg' _ _) x)

theorem measurable_section (hF : Measurable F) (x : Site) : Measurable fun η => F (x, η) :=
  hF.comp (measurable_const.prodMk measurable_id)

theorem measurable_summand (α : ℝ) (E : Axes N) (B : Finset Site)
    {r : SpinConfiguration N → ℝ} (hr : Measurable r) (hF : Measurable F) (x : Site) :
    Measurable fun η => ENNReal.ofReal (clock α E B η) * (ENNReal.ofReal (r η) * F (x, η)) :=
  (measurable_clock α E B).ennreal_ofReal.mul (hr.ennreal_ofReal.mul (measurable_section hF x))

/-- The conditions on the state under which the paths are used. -/
structure Walks (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  nonneg : 0 ≤ β
  gibbs : IsGibbsState β ν
  signs : Disintegrates β 0 E ν
  lively : ∀ᵐ η ∂(shade E ν).toMeasure, ∀ x, Lively β E x η

/-- The duality of one stay at a site. -/
theorem Walks.hold (h : Walks β E ν) (hα : 0 ≤ α) (hx : x ∈ B) (hF : Measurable F) :
    ENNReal.ofReal α * ∫⁻ η, ENNReal.ofReal (clock α E B η) *
        (ENNReal.ofReal (speed β E x η) * act (Walk.hold β E) F (x, η)) ∂(shade E ν).toMeasure +
      ∫⁻ η, ENNReal.ofReal (clock α E B η) *
        (ENNReal.ofReal (inflow β E x η) * act (Walk.hold β E) F (x, η)) ∂(shade E ν).toMeasure =
    ∫⁻ η, ENNReal.ofReal (clock α E B η) *
      (ENNReal.ofReal (magnet β 0 (amplitude E.q η) x) * F (x, η)) ∂(shade E ν).toMeasure := by
  have hm := measurable_act (Walk.hold β E) hF
  have h1 := lintegral_dual h.nonneg hα h.gibbs h.signs hx (h.lively.mono fun η hη => hη x)
    (measurable_section hF x)
  rw [← lintegral_const_mul _ (measurable_summand α E B
      (measurable_speed h.nonneg E x) hm x),
    ← lintegral_add_left ((measurable_summand α E B
      (measurable_speed h.nonneg E x) hm x).const_mul _)]
  refine Eq.trans (lintegral_congr fun η => ?_) (h1.trans (lintegral_congr fun η => ?_))
  · rw [← act_hold_site h.nonneg E hF, ENNReal.ofReal_add (mul_nonneg hα
      (speed_nonneg h.nonneg E x η)) (inflow_nonneg h.nonneg E x η), ENNReal.ofReal_mul hα]
    ring
  · have hc : 0 ≤ clock α E B η := (Real.exp_pos _).le
    rw [ENNReal.ofReal_mul hc, mul_assoc]

theorem ofReal_inflow (hβ : 0 ≤ β) (E : Axes N) (y : Site) (η : SpinConfiguration N) :
    ENNReal.ofReal (inflow β E y η) = ∑ x ∈ adjacent y, ENNReal.ofReal
      (β * (height β 0 (amplitude E.q η) x * height β 0 (amplitude E.p η) y)) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg hβ (mul_nonneg
    (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) x)
      (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) y)), inflow, pressure, Finset.mul_sum,
    Finset.mul_sum]
  exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun x _ => by ring)

/-- The duality of one step. The weight of the arrivals does not grow. -/
theorem Walks.step_le (h : Walks β E ν) (hα : 0 ≤ α) (hA : MeasurableSet A)
    (hAB : ∀ z ∈ A, z.1 ∈ B) (hF : Measurable F) :
    ENNReal.ofReal α * mass β α E ν B (act ((step h.nonneg E).restrict hA) F) +
      entry β α E ν B (act ((step h.nonneg E).restrict hA) F) ≤ entry β α E ν B F := by
  classical
  let G := A.indicator F
  have hG : Measurable G := hF.indicator hA
  let T (x y : Site) : ℝ≥0∞ := ∫⁻ η, ENNReal.ofReal (clock α E B η) * (ENNReal.ofReal
    (β * (height β 0 (amplitude E.q η) x * height β 0 (amplitude E.p η) y)) * G (y, η))
      ∂(shade E ν).toMeasure
  have hTm (x y : Site) : Measurable fun η => ENNReal.ofReal (clock α E B η) * (ENNReal.ofReal
      (β * (height β 0 (amplitude E.q η) x * height β 0 (amplitude E.p η) y)) * G (y, η)) :=
    measurable_summand α E B (((measurable_height h.nonneg 0 (Local.axisQ E) x).mul
      (measurable_height h.nonneg 0 (Local.axisP E) y)).const_mul β) hG y
  have hT0 (x y : Site) (hy : y ∉ B) : T x y = 0 := by
    have h0 (η : SpinConfiguration N) : G (y, η) = 0 :=
      indicator_of_notMem (fun hm => hy (hAB _ hm)) _
    simp only [T, h0, mul_zero, lintegral_zero]
  have hsite (x : Site) (hx : x ∈ B) :
      ENNReal.ofReal α * ∫⁻ η, ENNReal.ofReal (clock α E B η) * (ENNReal.ofReal (speed β E x η) *
          act ((step h.nonneg E).restrict hA) F (x, η)) ∂(shade E ν).toMeasure +
        ∫⁻ η, ENNReal.ofReal (clock α E B η) * (ENNReal.ofReal (inflow β E x η) *
          act ((step h.nonneg E).restrict hA) F (x, η)) ∂(shade E ν).toMeasure =
      ∑ y ∈ adjacent x, T x y := by
    have hm : Measurable fun w : State N =>
        ∑ y ∈ adjacent w.1, toss β E w.1 y w.2 * G (y, w.2) :=
      measurable_state fun x => Finset.measurable_fun_sum (adjacent x) fun y _ =>
        (measurable_toss h.nonneg E x y).mul (measurable_section hG y)
    have hstep (η : SpinConfiguration N) : act ((step h.nonneg E).restrict hA) F (x, η) =
        act (Walk.hold β E) (fun w => ∑ y ∈ adjacent w.1, toss β E w.1 y w.2 * G (y, w.2))
          (x, η) := (act_restrict _ hA F _).trans (act_step h.nonneg E hG _)
    simp only [hstep]
    rw [h.hold hα hx hm, ← lintegral_finsetSum _ fun y _ => hTm x y]
    refine lintegral_congr fun η => ?_
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc (ENNReal.ofReal (magnet β 0 _ x)), toss, ← ENNReal.ofReal_mul
      (magnet_nonneg h.nonneg le_rfl (amplitude_nonneg' _ _) x)]
    have he : magnet β 0 (amplitude E.q η) x *
        (β * (amplitude E.q η x * height β 0 (amplitude E.p η) y)) =
          β * (height β 0 (amplitude E.q η) x * height β 0 (amplitude E.p η) y) := by
      rw [height, height]
      ring
    rw [he]
  have hleft : ENNReal.ofReal α * mass β α E ν B (act ((step h.nonneg E).restrict hA) F) +
      entry β α E ν B (act ((step h.nonneg E).restrict hA) F) =
        ∑ x ∈ B, ∑ y ∈ adjacent x with y ∈ B, T x y := by
    rw [mass, entry, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hsite x hx]
    refine (Finset.sum_filter_of_ne fun y _ hy => ?_).symm
    by_contra hn
    exact hy (hT0 x y hn)
  rw [hleft, Finset.sum_comm' (t' := B) (s' := fun y => (adjacent y).filter (· ∈ B)) (by
    intro x y
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨adjacent_symm h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, adjacent_symm h.1.1, h.2⟩⟩)]
  refine Finset.sum_le_sum fun y _ => ?_
  refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
  rw [← lintegral_finsetSum _ fun x _ => hTm x y]
  refine lintegral_mono fun η => ?_
  dsimp only
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← ofReal_inflow h.nonneg]
  gcongr
  exact indicator_le_self _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end

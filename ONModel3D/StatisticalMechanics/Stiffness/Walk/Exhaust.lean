module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Confine
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Phase
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Potential
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! No path of the marked potential is lost at infinity. The marked mean is the limit
of the marked means of finite boxes, so the paths which leave a large box have a
small part in it and in the smaller potential,
continuity/scalar-variance/potential.md section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β R : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Λ Q B : Finset Site} {g : Site → ℝ} {A A' : Set (State N)}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {F G : State N → ℝ≥0∞}

/-- The states over a finite set of sites. -/
def above (N : ℕ+) (Λ : Finset Site) : Set (State N) := {z | z.1 ∈ Λ}

theorem measurableSet_above (Λ : Finset Site) : MeasurableSet (above N Λ) :=
  measurableSet_state fun x => MeasurableSet.const (x ∈ Λ)

/-- The mean sign absorbs the pole of the marked mean of a box. -/
theorem magnet_mul_confined_le (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (hg : ∀ x, 0 ≤ g x) (x : Site)
    (η : SpinConfiguration N) : magnet β 0 (amplitude E.p η) x * confined β R E Λ Q g x η ≤
      (∑ y ∈ Q, g y) / R ^ 2 := by
  set a := amplitude E.p η
  have ha : ∀ x, 0 ≤ a x := amplitude_nonneg' _ _
  have hK : 0 ≤ (∑ y ∈ Q, g y) / R ^ 2 := div_nonneg (Finset.sum_nonneg fun y _ => hg y) (sq_nonneg R)
  rcases (height_nonneg hβ le_rfl ha x).eq_or_lt with h | h
  · rw [confined, boxed, ← h, mul_zero, div_zero, mul_zero]
    exact hK
  have hx : 0 < a x := (ha x).lt_of_ne fun h1 => by simp [height, ← h1] at h
  have hm : 0 < magnet β 0 a x := pos_of_mul_pos_right (by rwa [height] at h) hx.le
  have h1 : ∑ y ∈ Q, boxKernel β 0 Λ a x y * g y ≤ a x * ∑ y ∈ Q, g y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hg y)
    exact (boxKernel_le_mul hβ le_rfl ha Λ x y).trans
      (mul_le_of_le_one_right hx.le (amplitude_le_one E η y).1)
  have h2 : magnet β 0 a x * confined β R E Λ Q g x η =
      (∑ y ∈ Q, boxKernel β 0 Λ a x y * g y) / a x / R ^ 2 := by
    change magnet β 0 a x * (_ / (R ^ 2 * (a x * magnet β 0 a x))) = _
    field_simp
    rfl
  rw [h2]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
  rwa [div_le_iff₀ hx, mul_comm]

theorem Walks.finite_confined (h : Walks β E ν) (R : ℝ) (hg : ∀ x, 0 ≤ g x)
    (hx : x ∈ Λ) : ∫⁻ η, ENNReal.ofReal (speed β E x η) *
      act (green ((step h.nonneg E).restrict (measurableSet_above Λ))) (value (confined β R E Λ Q g))
        (x, η) ∂(shade E ν).toMeasure ≠ ∞ := by
  have hV := measurable_value (measurable_confined h.nonneg R E Λ Q g)
  let K := (∑ y ∈ Q, g y) / R ^ 2
  have hK : 0 ≤ K := div_nonneg (Finset.sum_nonneg fun y _ => hg y) (sq_nonneg R)
  refine ne_top_of_le_ne_top ?_ (h.sum_le (measurableSet_above Λ) (fun z hz => hz) hx hV)
  have hs {q : Site → SpinConfiguration N → ℝ} {M : ℝ} (hq0 : ∀ y η, 0 ≤ q y η)
      (hq : ∀ y η, q y η * confined β R E Λ Q g y η ≤ M) :
      ∑ y ∈ Λ, ∫⁻ η, ENNReal.ofReal (clock (tick Λ) E Λ η) * (ENNReal.ofReal (q y η) *
        value (confined β R E Λ Q g) (y, η)) ∂(shade E ν).toMeasure ≠ ∞ := by
    refine ENNReal.sum_ne_top.mpr fun y _ => ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top : ENNReal.ofReal M ≠ ∞) ?_
    refine (lintegral_mono fun η => ?_).trans_eq ((lintegral_const _).trans
      (by rw [measure_univ, mul_one]))
    refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
      (clock_le_one (tick_nonneg Λ) E Λ η))).trans ?_
    rw [value, ← ENNReal.ofReal_mul (hq0 y η)]
    exact ENNReal.ofReal_le_ofReal (hq y η)
  refine ENNReal.mul_ne_top (toll_ne_top Λ) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hs (M := K) (speed_nonneg h.nonneg E) fun y η => ?_),
      hs (M := 6 * β * K) (inflow_nonneg h.nonneg E) fun y η => ?_⟩)
  · have h1 := magnet_mul_confined_le (Λ := Λ) (Q := Q) h.nonneg R E hg y η
    have hn0 := magnet_nonneg h.nonneg le_rfl (amplitude_nonneg' E.q η) y
    calc _ = magnet β 0 (amplitude E.q η) y * (magnet β 0 (amplitude E.p η) y *
          confined β R E Λ Q g y η) := by rw [speed]; ring
      _ ≤ magnet β 0 (amplitude E.q η) y * K := mul_le_mul_of_nonneg_left h1 hn0
      _ ≤ K := mul_le_of_le_one_left hK (magnet_le_one _ _ _ _)
  · have h1 := magnet_mul_confined_le (Λ := Λ) (Q := Q) h.nonneg R E hg y η
    have hp0 := pressure_nonneg h.nonneg (amplitude_nonneg' E.q η) y
    have hp : pressure β (amplitude E.q η) y ≤ β * 6 := mul_le_mul_of_nonneg_left
      (sum_adjacent_le (fun y => height_le_one β 0 (Local.axisQ E) η y) y) h.nonneg
    have ha0 := amplitude_nonneg' E.p η y
    have ha1 := (amplitude_le_one E η y).1
    calc _ = (amplitude E.p η y * pressure β (amplitude E.q η) y) * (magnet β 0 (amplitude E.p η) y *
          confined β R E Λ Q g y η) := by rw [inflow, height]; ring
      _ ≤ (1 * (β * 6)) * K := mul_le_mul (mul_le_mul ha1 hp hp0 zero_le_one) h1
          (mul_nonneg (magnet_nonneg h.nonneg le_rfl (amplitude_nonneg' _ _) y)
            (confined_nonneg h.nonneg R E hg y η)) (by have := h.nonneg; positivity)
      _ = _ := by ring

theorem green_mono_set (P : Kernel (State N) (State N)) (hA : MeasurableSet A)
    (hA' : MeasurableSet A') (h : A ⊆ A') (hF : Measurable F) (z : State N) :
    act (green (P.restrict hA)) F z ≤ act (green (P.restrict hA')) F z := by
  rw [act_green_split P hA hA' h hF]
  exact act_mono _ (fun w => le_self_add) z

/-- The expected loss of the paths in the box of radius n. -/
def killed (hβ : 0 ≤ β) (E : Axes N) (r : Site → SpinConfiguration N → ℝ) (n : ℕ) :
    State N → ℝ≥0∞ :=
  act (green ((step hβ E).restrict (measurableSet_above (box n)))) (loss β E r)

/-- The expected value at the exit from the box of radius n. -/
def fled (hβ : 0 ≤ β) (E : Axes N) (G : State N → ℝ≥0∞) (n : ℕ) : State N → ℝ≥0∞ :=
  act (green ((step hβ E).restrict (measurableSet_above (box n))))
    (act (step hβ E) ((above N (box n))ᶜ.indicator G))

theorem killed_mono (hβ : 0 ≤ β) (E : Axes N) {r : Site → SpinConfiguration N → ℝ}
    (hr : ∀ y, Measurable (r y)) (z : State N) : Monotone fun n => killed hβ E r n z :=
  fun _ _ h => green_mono_set _ _ _ (fun _ hw => monotone_nat_of_le_succ Pressure.box_succ h hw) (measurable_loss hβ E hr) z

/-- The value of a solution pays for the loss in a box and for the exits. -/
theorem killed_add_fled_le (hβ : 0 < β) {W r : Site → SpinConfiguration N → ℝ}
    (hb : ∀ y, Solves β E W r y) (hW : ∀ y, Measurable (W y)) (hr : ∀ y, Measurable (r y))
    (hW0 : ∀ y η, 0 ≤ W y η) (hr0 : ∀ y η, 0 ≤ r y η) (n : ℕ) {z : State N}
    (hz : z ∈ within β E) :
    killed hβ.le E r n z + fled hβ.le E (value W) n z ≤ value W z := by
  have hA := measurableSet_above (N := N) (box n)
  have hV := measurable_value hW
  have hl := measurable_loss hβ.le E hr
  have hf := measurable_act (step hβ.le E) (hV.indicator hA.compl)
  have hQ := act_restrict_mono_on (E := E) hβ.le hA fun z hz w _ hw => next_within hβ hz hw
  rw [killed, fled, ← act_add _ hl]
  refine green_le_of_super (S := within β E) (measurable_plus hl hf) hV (fun w hw => ?_) hQ hz
  have h1 := (hb w.1).act_le hβ hW hr hW0 hr0 hw
  refine le_trans (le_of_eq ?_) h1
  have h2 : act (step hβ.le E) (value W) w = act (step hβ.le E) ((above N (box n)).indicator
      (value W)) w + act (step hβ.le E) ((above N (box n))ᶜ.indicator (value W)) w := by
    rw [← act_add _ (hV.indicator hA)]
    exact lintegral_congr fun v => (congrFun (indicator_self_add_compl _ (value W)) v).symm
  change _ = act (step hβ.le E) (value W) w + loss β E r w
  rw [act_restrict, h2]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end

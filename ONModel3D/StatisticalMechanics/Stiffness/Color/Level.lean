module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Passage
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Disintegrate
import Mathlib.Tactic.Linarith

/-! The conditional means of free regions in small positive fields converge to the
conditional means of the infinite volume. The mean signs are below those of fixed
boxes, and their means are the means of the spin,
continuity/scalar-variance/potential.md, section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open ExternalField (freeLaw)
open Frozen (IsSelectedState)
open LeeYang (mean)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β H h : ℝ} {e u : Spin N} {E : Axes N}
  {ν : ProbabilityMeasure (SpinConfiguration N)}
  {l : Filter (ℝ × Finset Site)} {Λ : Finset Site} {x : Site}

theorem continuous_amplitude_at (v : SpinSpace N) (x : Site) :
    Continuous fun σ : SpinConfiguration N => amplitude v σ x :=
  (continuous_coordinate_at v x).abs

theorem continuous_plusBox_of {X : Type*} [TopologicalSpace X] {s : X → ℝ} {a : X → Site → ℝ}
    (β : ℝ) (hx : x ∈ Λ) (hs : Continuous s) (ha : Continuous a) :
    Continuous fun z => plusBox β (s z) (a z) Λ fun ω => sign (ω x) :=
  Continuous.comp (g := fun p : ℝ × (Site → ℝ) => plusBox β p.1 p.2 Λ fun ω => sign (ω x))
    (f := fun z => (s z, a z)) (continuous_plusBox β hx) (hs.prodMk ha)

/-- The conditional mean in a region with free boundary. -/
def freeHeight (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x : Site) : ℝ :=
  a x * plusBox β s (confine Λ a) Λ fun ω => sign (ω x)

theorem continuous_freeHeight (β s : ℝ) (v : SpinSpace N) (hx : x ∈ Λ) :
    Continuous fun σ : SpinConfiguration N => freeHeight β s Λ (amplitude v σ) x :=
  (continuous_amplitude_at v x).mul (continuous_plusBox_of β hx continuous_const
    ((continuous_confine Λ).comp (continuous_amplitude v)))

theorem within_amplitude_fill (v : SpinSpace N) (τ : SpinConfiguration N) (η : Pattern N Λ) :
    within Λ (amplitude v (fillRegion Λ τ η)) = fun i => |Mark.along v (Mark.vectors η) i| := by
  funext i
  exact congrArg abs (congrFun (within_fill v τ η) i)

/-- The free conditional mean has the mean of the coordinate. -/
theorem integral_freeHeight (β : ℝ) (e : Spin N) (h : ℝ) (E : Axes N) (hx : x ∈ Λ) :
    ∫ σ, freeHeight β (along e h E.q) Λ (amplitude E.q σ) x ∂(freeLaw β e h Λ).toMeasure =
      ∫ σ, coordinate E.q σ x ∂(freeLaw β e h Λ).toMeasure := by
  rw [integral_free β e h Λ (continuous_freeHeight β _ E.q hx),
    integral_free β e h Λ (continuous_coordinate_at E.q x)]
  have h2 : Mark.along E.q (fun _ : ↥Λ => h • e.val) = fun _ => along e h E.q :=
    funext fun i => along_field e h E.q i
  have h3 := mean_coordinate_q (E := E) (H := fun _ : ↥Λ => h • e.val) ⟨x, hx⟩ (inner_symm β Λ)
  rw [h2] at h3
  refine Eq.trans (congrArg _ (funext fun η => ?_)) (h3.symm.trans (congrArg _ (funext fun η => ?_)))
  · have h4 := freeReading_own β (along e h E.q) Λ
      (amplitude E.q (fillRegion Λ (fun _ => e) η)) ⟨x, hx⟩
    rw [freeHeight, ← h4, freeReading, within_amplitude_fill]
    exact congrArg (· * _) (congrFun (within_amplitude_fill E.q (fun _ => e) η) ⟨x, hx⟩)
  · exact (congrFun (within_fill E.q (fun _ => e) η) ⟨x, hx⟩).symm

/-- The conditional means of the boxes converge in mean. -/
theorem tendsto_integral_plusBox (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) (x : Site) :
    Tendsto (fun n => ∫ σ, amplitude u.val σ x *
        plusBox β s (amplitude u.val σ) (box n) (fun ω => sign (ω x)) ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, height β s (amplitude u.val σ) x ∂ν.toMeasure)) := by
  have hc : ∀ᶠ n in atTop, Continuous fun σ : SpinConfiguration N => amplitude u.val σ x *
      plusBox β s (amplitude u.val σ) (box n) (fun ω => sign (ω x)) := by
    filter_upwards [tendsto_box.eventually (eventually_ge_atTop {x})] with n hn
    exact (continuous_amplitude_at u.val x).mul (continuous_plusBox_of β
      (hn (Finset.mem_singleton_self x)) continuous_const (continuous_amplitude u.val))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (hc.mono fun n hn => hn.aestronglyMeasurable) (.of_forall fun n => .of_forall fun σ => ?_)
    (integrable_const _) (.of_forall fun σ => ((tendsto_plusBox hβ (amplitude_nonneg _ σ) s
      (Frozen.continuous_sign x)).comp tendsto_box).const_mul _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (amplitude_nonneg _ σ x)]
  exact (mul_le_mul (amplitude_mem u σ x).2 (plusBox_abs_le fun ω => (Frozen.sign_abs _).le)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The free conditional means are near those of the infinite volume. -/
theorem near_height (hν : IsSelectedState β e H ν) (hβ : 0 < β) (hl : IsApproach β e H ν l)
    (hq : 0 ≤ ⟪e.val, E.q⟫_ℝ) (x : Site) : Near l (fun p => freeLaw β e p.1 p.2) ν
      (fun p σ => freeHeight β (along e p.1 E.q) p.2 (amplitude E.q σ) x)
        fun σ => height β (along e H E.q) (amplitude E.q σ) x := by
  let u : Spin N := Local.axisQ E
  have hs : 0 ≤ along e H E.q := mul_nonneg hν.strength hq
  refine .of_upper hl.law ?_ (integrable_height hβ.le hs u x) (fun ε hε => ?_) fun ε hε => ?_
  · filter_upwards [hl.contains {x}] with p hp
    exact integrable_spin (continuous_freeHeight β _ E.q (hp (Finset.mem_singleton_self x)))
  · have h1 := tendsto_map hl.law ⟨fun σ => coordinate E.q σ x, continuous_coordinate_at E.q x⟩
    have h2 : ∫ σ, height β (along e H E.q) (amplitude E.q σ) x ∂ν.toMeasure =
        ∫ σ, coordinate E.q σ x ∂ν.toMeasure :=
      (integral_height (u := u) hν hβ hq x).trans (integral_coordinate hν.stationary E.q x).symm
    rw [h2]
    filter_upwards [h1.eventually_const_lt (sub_lt_self _ hε), hl.contains {x}] with p h3 h4
    rw [integral_freeHeight β e p.1 E (h4 (Finset.mem_singleton_self x))]
    exact (sub_lt_iff_lt_add.mp h3).le
  · obtain ⟨n, hn, hx⟩ := (((tendsto_integral_plusBox (ν := ν) hβ.le (along e H E.q) u x).eventually_lt_const
      (lt_add_of_pos_right _ hε)).and (tendsto_box.eventually (eventually_ge_atTop {x}))).exists
    have hx : x ∈ box n := hx (Finset.mem_singleton_self x)
    have hF : Continuous fun p : ℝ × SpinConfiguration N => amplitude E.q p.2 x *
        plusBox β p.1 (amplitude E.q p.2) (box n) fun ω => sign (ω x) :=
      ((continuous_amplitude_at E.q x).comp continuous_snd).mul (continuous_plusBox_of β hx
        continuous_fst ((continuous_amplitude E.q).comp continuous_snd))
    refine ⟨⟨_, hF.comp (Continuous.prodMk_right (along e H E.q))⟩, ?_, fun σ =>
      mul_le_mul_of_nonneg_left (magnet_le_plusBox hβ.le (amplitude_nonneg _ σ) _ _ x)
        (amplitude_nonneg _ σ x), hn.le⟩
    filter_upwards [(hl.along E.q).eventually (eventually_uniform hF _ hε), hl.positive,
      hl.contains (box n)] with p h2 h3 h4 σ
    have h5 := (abs_le.mp (h2 σ)).2
    have h6 := mul_le_mul_of_nonneg_left (plusBox_confine_le hβ.le (mul_nonneg h3.le hq)
      (amplitude_nonneg E.q σ) h4 hx) (amplitude_nonneg E.q σ x)
    change freeHeight _ _ _ _ _ ≤ amplitude E.q σ x *
      plusBox β (along e H E.q) (amplitude E.q σ) (box n) (fun ω => sign (ω x)) + ε
    rw [freeHeight]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end

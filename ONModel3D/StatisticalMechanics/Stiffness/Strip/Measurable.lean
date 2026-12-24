module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Coefficient
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Joint

/-! The potential, the coefficients and the balanced potential are measurable and
only read the environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
variable {N : ℕ+} {β : ℝ} {n : ℕ}

theorem measurable_height' (hβ : 0 ≤ β) (v : SpinSpace N) (x : Site) :
    Measurable fun η : SpinConfiguration N => height β 0 (amplitude v η) x := by
  have h := Span.measurable_lifted hβ none v x
  simpa only [Span.lifted_none] using h

theorem measurable_excess (hβ : 0 ≤ β) (v : SpinSpace N) (x y : Site) :
    Measurable fun η : SpinConfiguration N => excess β (amplitude v η) x y :=
  (measurable_kernel hβ le_rfl (fun η x => amplitude_nonneg' v η x)
    (Measurable.of_eval fun z => Local.measurable_amplitude v z) x y).sub
      (((Local.measurable_amplitude v x).mul (Local.measurable_amplitude v y)).mul
        (Local.measurable_signCovariance hβ 0 v x y))

theorem measurable_bulk (hβ : 0 ≤ β) (E : Axes N) (R : ℕ) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) : Measurable (bulk β E R Q g x) :=
  (Finset.measurable_fun_sum _ fun y _ => (measurable_excess hβ E.p x y).mul_const _).div
    ((measurable_height' hβ E.p x).const_mul _)

theorem measurable_mass (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) (g : Site → ℝ) :
    Measurable (mass β E L R g) := by
  refine (Finset.measurable_fun_sum _ fun x _ => Measurable.const_mul ?_ _).div_const _
  have h := Span.measurable_lifted hβ (some (zone L R)) E.p x
  simpa only [Span.lifted_some] using h

theorem measurable_load (hβ : 0 ≤ β) (E : Axes N) (hn : 1 ≤ n) (L R : ℕ) :
    Measurable (load β E n L R) :=
  (Finset.measurable_fun_sum _ fun x _ => Span.measurable_raisedCost hβ E hn _ x).div_const _

theorem continuous_gate (c d₀ : ℝ) : Continuous fun p : ℝ × ℝ => gate c d₀ p.1 p.2 :=
  (Real.smoothTransition.continuous.comp ((continuous_fst.div_const c).sub continuous_const)).mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_snd.div_const d₀)))

theorem measurable_lead (hβ : 0 ≤ β) (E : Axes N) (hn : 1 ≤ n) (c d₀ : ℝ) (L R : ℕ) :
    Measurable (lead β E n c d₀ L R) :=
  (continuous_gate c d₀).measurable.comp
    ((measurable_mass hβ E L R 1).prodMk (measurable_load hβ E hn L R))

theorem measurable_offset (hβ : 0 ≤ β) (E : Axes N) (hn : 1 ≤ n) (c d₀ : ℝ) (L R : ℕ)
    (g : Site → ℝ) : Measurable (offset β E n c d₀ L R g) :=
  (measurable_lead hβ E hn c d₀ L R).mul
    ((measurable_mass hβ E L R g).div (measurable_mass hβ E L R 1))

theorem measurable_balanced (hβ : 0 ≤ β) (E : Axes N) (hn : 1 ≤ n) (c d₀ : ℝ) (L R : ℕ)
    (g : Site → ℝ) (x : Site) : Measurable (balanced β E n c d₀ L R g x) :=
  ((measurable_lead hβ E hn c d₀ L R).mul (measurable_bulk hβ E R _ g x)).sub
    ((measurable_offset hβ E hn c d₀ L R g).mul (measurable_bulk hβ E R _ 1 x))

theorem lead_cover (β : ℝ) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ) (η : SpinConfiguration N) :
    lead β E n c d₀ L R (cover E η) = lead β E n c d₀ L R η := by
  simp only [lead, mass, load, Span.raisedCost, amplitude_p_cover, amplitude_q_cover]

theorem offset_cover (β : ℝ) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ) (g : Site → ℝ)
    (η : SpinConfiguration N) :
    offset β E n c d₀ L R g (cover E η) = offset β E n c d₀ L R g η := by
  rw [offset, offset, lead_cover]
  simp only [mass, amplitude_p_cover]

theorem balanced_cover (β : ℝ) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) :
    balanced β E n c d₀ L R g x (cover E η) = balanced β E n c d₀ L R g x η := by
  rw [balanced, balanced, lead_cover, offset_cover, bulk_cover, bulk_cover]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end

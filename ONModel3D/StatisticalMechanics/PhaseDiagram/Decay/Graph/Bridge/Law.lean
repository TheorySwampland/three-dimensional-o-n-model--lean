module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Labels
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Vacancy

/-! The measure `Π` of the times of `k` designated ordinary bridges, traceaxis/active.md
(4). Its density against independent chains is the vacuum at the squared radii left by all
bridges, divided by the vacuum once. The mean of the remaining model under `Π` is one part
of the full table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal NNReal
open StatisticalMechanics.LeeYang (mean)
open LayerBridge.Capacity (exchange)
open Product (labels table)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (Reading Z act mix measurable_Z)
open QuantumFieldTheory.SpinField.Critical.Charge (coord Transverse spinProj)
open Duration Duration.Cut

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N} {k : ℕ}

/-- The density of the bridges against independent chains. -/
def density (g : Bridge.Graph I E) (i j : Fin N) (t : I → ℝ) : ℝ≥0∞ :=
  (below 1).indicator (fun t => vacancy g i j (1 - t) / vacancy g i j 1) t

omit [DecidableEq I] in
theorem measurable_density (g : Bridge.Graph I E) (i j : Fin N) : Measurable (density g i j) :=
  (((measurable_vacancy g i j).comp (measurable_const.sub measurable_id)).div_const _).indicator
    (measurableSet_below 1)

/-- The times of the bridges from `f l` to `h l`, divided by one vacuum. -/
def bridges (g : Bridge.Graph I E) (i j : Fin N) (f h : Fin k → I → ℝ) :
    Measure (Fin k → I → ℝ) :=
  (free g f h).withDensity fun T => density g i j (total T)

variable (g : Bridge.Graph I E) (f h : Fin k → I → ℝ)

theorem lintegral_bridges {A : (Fin k → I → ℝ) → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ T, A T ∂bridges g i j f h = ∫⁻ T, density g i j (total T) * A T ∂free g f h :=
  lintegral_withDensity_eq_lintegral_mul _
    ((measurable_density g i j).comp (measurable_total k)) hA

/-- The times are nonnegative and leave a positive radius at every site. -/
theorem bridges_support : ∀ᵐ T ∂bridges g i j f h, (∀ l, 0 ≤ T l) ∧ ∀ x, total T x < 1 := by
  have hm : MeasurableSet {T : Fin k → I → ℝ | total T ∈ below 1} :=
    measurable_total k (measurableSet_below 1)
  refine Filter.Eventually.and ((withDensity_absolutelyContinuous _ _).ae_le
    (free_nonneg g f h)) ?_
  refine (ae_withDensity_iff ((measurable_density g i j).comp (measurable_total k))).mpr ?_
  refine .of_forall fun T hT => ?_
  by_contra hn
  have hs : total T ∉ below 1 := hn
  exact hT (show density g i j (total T) = 0 from indicator_of_notMem hs _)

/-- A reading of the squared radii left by all bridges. -/
theorem bridges_read {B F : Reading I} (hB : Measurable B) (hF : Measurable F)
    (hm : ∀ r : I → ℝ, (∀ x, 0 < r x) → B r * vacancy g i j r = F r) :
    ∫⁻ T, B (1 - total T) ∂bridges g i j f h = joint g k f h F 1 / vacancy g i j 1 := by
  have hA : Measurable fun T : Fin k → I → ℝ => B (1 - total T) :=
    hB.comp (measurable_const.sub (measurable_total k))
  have hC : Measurable fun T : Fin k → I → ℝ =>
      (below 1).indicator (fun t => F (1 - t)) (total T) :=
    (measurable_read hF 1).comp (measurable_total k)
  rw [lintegral_bridges g f h hA, joint_free g f h (q := 1) hF (fun _ => one_pos) le_rfl, div_eq_mul_inv,
    ← lintegral_mul_const _ hC]
  refine lintegral_congr fun T => ?_
  rw [density]
  by_cases hT : total T ∈ below 1
  · rw [indicator_of_mem hT, indicator_of_mem hT, ← hm (1 - total T) fun x => sub_pos.mpr (hT x),
      div_eq_mul_inv]
    ring
  · rw [indicator_of_notMem hT, indicator_of_notMem hT, zero_mul, zero_mul]

variable {u v : E → I} {J : E → ℝ} {G : (I → Transverse i j) → ℝ} {P M : Multiset (I → ℝ)}

/-- The integral of a mean at the remaining radii, as composed chains. -/
theorem bridges_level (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    ∫⁻ T, ENNReal.ofReal (level u v J i j (1 - total T) G P M)
        ∂bridges (graph u v J hJ) i j f h =
      joint (graph u v J hJ) k f h (blend (flat I i j) (tilt (graph u v J hJ) G)
        (Duration.Cut.value (graph u v J hJ) (tablet P M))) 1 / vacancy (graph u v J hJ) i j 1 := by
  let g := graph u v J hJ
  let F := blend (flat I i j) (tilt g G) (Duration.Cut.value g (tablet P M))
  have hF : Measurable F := measurable_blend _ (measurable_tilt g hG) (measurable_value g _)
  have hv := measurable_vacancy g i j
  have he (r : I → ℝ) (hr : ∀ x, 0 < r x) : F r / vacancy g i j r =
      ENNReal.ofReal (level u v J i j r G P M) := by
    change blend _ _ _ r / _ = _
    rw [← level_vacancy hij hJ hr hG h₀ hP hM, ENNReal.mul_div_cancel_right
      (vacancy_ne_zero hij hJ hr) (vacancy_ne_top hij hJ hr)]
  rw [← bridges_read (i := i) (j := j) g f h (hF.div hv) hF fun r hr => ENNReal.div_mul_cancel
    (vacancy_ne_zero hij hJ hr) (vacancy_ne_top hij hJ hr)]
  refine lintegral_congr_ae ?_
  filter_upwards [bridges_support (i := i) (j := j) g f h] with T hT
  exact (he _ fun x => sub_pos.mpr (hT.2 x)).symm

omit [DecidableEq I] in
theorem mean_vacancy (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    blend (flat I i j) (tilt (graph u v J hJ) G)
        (Duration.Cut.value (graph u v J hJ) (tablet P M)) 1 / vacancy (graph u v J hJ) i j 1 =
      ENNReal.ofReal (mean (exchange u v J) fun σ =>
        (labels i j P M σ).re * G fun x => (spinProj i j (σ x)).val) := by
  have h₁ : ∀ x : I, (0 : ℝ) < (1 : I → ℝ) x := fun _ => one_pos
  rw [← level_vacancy hij hJ h₁ hG h₀ hP hM, ENNReal.mul_div_cancel_right
    (vacancy_ne_zero hij hJ h₁) (vacancy_ne_top hij hJ h₁), level_one]

/-- The remaining model under `Π` is at most the full table with the ends of the bridges. -/
theorem bridges_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    ∫⁻ T, ENNReal.ofReal (level u v J i j (1 - total T) G P M)
        ∂bridges (graph u v J hJ) i j f h ≤
      ENNReal.ofReal (mean (exchange u v J) fun σ =>
        (labels i j (ends f + P) (ends h + M) σ).re *
          G fun x => (spinProj i j (σ x)).val) := by
  have hφ := measurable_tilt (graph u v J hJ) hG
  have hs {f : Fin k → I → ℝ} {P : Multiset (I → ℝ)} (hf : ∀ l, 0 ≤ f l) (hP : ∀ f ∈ P, 0 ≤ f) :
      ∀ p ∈ ends f + P, 0 ≤ p := fun p hp =>
    (Multiset.mem_add.mp hp).elim (ends_nonneg hf p) (hP p)
  rw [bridges_level f h hij hJ hG h₀ hP hM, ← mean_vacancy hij hJ hG h₀ (hs hf hP) (hs hh hM),
    joint_blend _ _ hφ (measurable_value _ _), tablet_add]
  exact ENNReal.div_le_div_right (blend_mono _ fun s hs _ => joint_value_le _ k f h _ hs) _

/-- With all negative ends in one window the bridges exhaust the pairings, each of the `k !`
pairings having the same weight. -/
theorem bridges_eq (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    (hf : ∀ l, 0 ≤ f l) {W : I → ℝ} (hW : 0 ≤ W) :
    (k.factorial : ℝ≥0∞) * ∫⁻ T, ENNReal.ofReal (level u v J i j (1 - total T) G 0 0)
        ∂bridges (graph u v J hJ) i j f (fun _ => W) =
      ENNReal.ofReal (mean (exchange u v J) fun σ =>
        (labels i j (ends f) (Multiset.replicate k W) σ).re *
          G fun x => (spinProj i j (σ x)).val) := by
  have hφ := measurable_tilt (graph u v J hJ) hG
  have hm := measurable_Z (graph u v J hJ)
  rw [bridges_level f _ hij hJ hG h₀ (by simp) (by simp), tablet_zero,
    show Duration.Cut.value (graph u v J hJ) 1 = Z _ from funext (value_one _),
    ← mean_vacancy hij hJ hG h₀ (ends_nonneg hf) fun p hp => (Multiset.eq_of_mem_replicate hp).symm ▸ hW,
    joint_blend _ _ hφ hm, ← mul_div_assoc,
    ← blend_scale _ hφ (measurable_joint _ k _ _ hm)]
  exact congrArg (· / _) (blend_congr _ fun s hs _ => (value_joint _ k f W hs).symm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end

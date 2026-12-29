module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Widths
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal

/-! A normalized positive preparation has the polynomial price
needed for the lattice translation estimates. The same is true if
the order of its slots is reflected before placing the point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open scoped Topology
open Analytic (Widths)
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg prediction_smul prediction_mirror)
open Detection.Positive (sample)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
    {a : κ → ℝ} {Y : κ → ι → Wall.Observable} {d t C : ℝ}
    {p : ℕ} {X : ι → Reading}

def point (a : κ → ℝ) (Y : κ → ι → Wall.Observable) (d : ℝ) (z : κ × ι) : Reading :=
  (a z.1)^(-d) • ⇑(Y z.1 z.2)

theorem window_price (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hC : 0 < C)
    (hn : Tendsto N l atTop) (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ e in m, 0 < a e)
    (hw : ∀ᶠ e in m, Detection.Positive.Window l N (Y e) (a e) d C) :
    ∃ B > (0:ℝ), Widths (m.curry l) (fun z => N z.2) ⌈d⌉₊ B (point a Y d) := by
  obtain ⟨B,hB,hb⟩ := Detection.Positive.full (N := N) (l := l) ht hd hC
  refine ⟨B,hB,fun s hs hu => eventually_curry_iff.mpr ?_⟩
  filter_upwards [hp,hw,ha.eventually_le_const (by positivity : 0 < s/16)] with e he hwe hse
  filter_upwards [hb he (show 16*a e ≤ s by linarith) hn hwe] with i hi
  have hc : 0 < (a e)^(-d) := by positivity
  refine ⟨(IsBoundedObservable.of_continuous (Y e i).continuous).smul _,
    fun _ _ h => congrArg ((a e)^(-d) * ·) (hi.1 h),?_⟩
  have hz : s^⌈d⌉₊ ≤ s^d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hs hu (Nat.le_ceil _)
  refine (mul_le_mul_of_nonneg_right hz (prediction_nonneg ..)).trans ?_
  change s^d * prediction ((a e)^(-d) • ⇑(Y e i)) ⌊s*N i⌋₊ ≤ B
  rw [prediction_smul,abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi.2 hc.le)
    (by positivity : 0 ≤ s^d)).trans_eq ?_
  rw [Real.div_rpow he.le hs.le,Real.rpow_neg he.le]
  field_simp

def reverse (Y : Reading) (σ : Spin) := Y (σ ∘ (Normal.axis 2).mirror 0)

theorem reverse_price (h : Widths l N p C X) :
    Widths l N p C (fun i => reverse (X i)) := by
  intro s hs hu
  filter_upwards [h s hs hu] with i hi
  refine ⟨?_,?_,?_⟩
  · obtain ⟨hm,A,hA⟩ := hi.1
    exact ⟨hm.comp (Measurable.of_eval fun _ => measurable_pi_apply _),A,fun _ => hA _⟩
  · intro σ τ he
    apply hi.2.1
    intro y hy
    apply he
    have hv := ((Normal.axis 2).mirror_isometry 0).dist_eq y 0
    rw [show (Normal.axis 2).mirror 0 0 = 0 by simp,dist_zero_right,dist_zero_right] at hv
    exact Critical.mem_box_norm.mpr (hv.le.trans (Critical.mem_box_norm.mp hy))
  unfold reverse
  rw [prediction_mirror]
  exact hi.2.2

theorem upper_eq (N : ι → ℕ) (a : κ → ℝ) (Y : κ → ι → Wall.Observable)
    (d t : ℝ) (z : κ × ι) :
    upperPoint N a Y d t z =
      vertical (⌊t*N z.2⌋₊:ℤ) (reverse (point a Y d z)) := by
  funext σ
  apply congrArg (point a Y d z)
  funext y
  apply congrArg σ
  ext j
  rw [Normal.axis_mirror]
  by_cases h : j = 2
  · subst j
    simp [Stiffness.Markov.mirror,Detection.Positive.Transfer.move,axisReflection,add_comm]
  simp [Stiffness.Markov.mirror,Detection.Positive.Transfer.move,axisReflection,h]

theorem paid (h : Widths l N p C X) (hc : 0 < C) (hs : 0 < t) (hu : t ≤ 1) :
    Paid l (fun i => ⌊t*N i⌋₊) X := by
  refine ⟨C/t^p,by positivity,?_⟩
  filter_upwards [h t hs hu] with i hi
  exact ⟨hi.1,hi.2.1,(le_div_iff₀' (by positivity)).mpr hi.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end

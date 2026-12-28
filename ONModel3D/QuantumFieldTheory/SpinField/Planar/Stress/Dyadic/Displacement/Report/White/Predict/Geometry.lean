module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A single concentric gap around the reading wall
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict

open Critical NonGaussian MeasureTheory ProbabilityTheory InformationTheory StatisticalMechanics
open Scaling.Equator.Window
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r t : ℕ}

open Filter Finset
variable {δ C ε : ℝ}

/-- The information of the true wall, expressed in the same finite
marginal entropy convention as the noisy panel. -/
theorem wall_cmi (hν : IsFreeBoundaryState betaChi ν) (hr : r < t) :
    Layer.cmi ν ∅ (box r) (cubeWall t) = (Layer.info r t ν).toReal := by
  have h₀ : Layer.marginalEntropy ν ∅ = 0 := by
    simp [Layer.marginalEntropy, windowDensity_apply, conditionalDensity, QFTModel.ONModel3D.weight, incidentBonds]
  have hs : box (t-1) ⊆ box t := Cut.box_subset (by omega)
  have hh : neighborhood (box (t-1)) ⊆ box t := by
    simpa only [show t-1+1 = t by omega] using Activation.neighborhood_box (t-1)
  have hw : cubeWall t ⊆ box t := sdiff_subset
  have hq : box t \ cubeWall t = box (t-1) := by
    unfold cubeWall
    ext x
    simp only [Finset.mem_sdiff]
    have h : x ∈ box (t-1) → x ∈ box t := fun hx => hs hx
    tauto
  have hq' : box t \ (box r ∪ cubeWall t) = box (t-1) \ box r := by
    rw [← hq]
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  have hb := Layer.Ramp.entropy hν hw (by rw [hq]; exact hh)
  have hc := Layer.Ramp.entropy hν
    (union_subset (Cut.box_subset hr.le) hw) (by
      rw [hq']
      exact (Layer.Ramp.neighbors sdiff_subset).trans hh)
  rw [hq] at hb
  rw [hq'] at hc
  rw [Layer.cmi, empty_union, empty_union, h₀, Layer.info_toReal hν hr]
  linarith only [hb,hc]

def offset (δ : ℝ) (r : ℕ) : ℕ := ⌊δ * (↑(2*r) : ℝ)⌋₊ + 1

theorem offset_pos (δ : ℝ) (r : ℕ) : 1 ≤ offset δ r := Nat.succ_pos _

private theorem centered (S : Finset Site) : move 0 S = S := by
  ext x
  simpa using mem_move (Λ := S) 0 x

theorem small_ball (r : ℕ) : Ramp.ball 0 (2*r) 1 = box (2*r) := by
  rw [Ramp.ball, centered, one_mul, Nat.floor_natCast]

theorem large_ball (hδ : 0 < δ) (r : ℕ) :
    Ramp.ball 0 (2*r) (1+δ) = box (2*r+offset δ r-1) := by
  rw [Ramp.ball, centered, add_mul, one_mul, add_comm, Nat.floor_add_natCast (by positivity)]
  unfold offset
  congr 1
  omega

def shell (r : ℕ) (hδ : 0 < δ) (hu : δ ≤ 1) : Ramp.Gap 0 (2*r) ∅ where
  a := 1
  b := 1+δ
  one := le_rfl
  lt := lt_add_of_pos_right _ hδ
  two := by linarith only [hu]
  P := box r
  Q := cubeWall (2*r+offset δ r)
  inside := by rw [small_ball]; exact Cut.box_subset (by omega)
  outside := by rw [large_ball hδ]; exact sdiff_disjoint
  left_free := disjoint_empty_right _
  right_free := disjoint_empty_right _

theorem shell_width (r : ℕ) (hδ : 0 < δ) (hu : δ ≤ 1) : (shell r hδ hu).width = δ := by
  change (1:ℝ) + δ - 1 = δ
  ring

theorem shell_support (hδ : 0 < δ) (hu : δ ≤ 1) (hr : 8 * offset δ r ≤ r) :
    (shell r hδ hu).band ⊆ band r := by
  change Ramp.ball 0 (2*r) (1+δ) \ Ramp.ball 0 (2*r) 1 ⊆ _
  rw [small_ball, large_ball hδ, band]
  exact sdiff_subset_sdiff (Cut.box_subset (by omega)) (Cut.box_subset (by omega))

theorem choose_offset (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ r : ℕ in atTop,
      8 * offset δ r ≤ r ∧ C * offset δ r / r ≤ ε := by
  let δ := min (1/32 : ℝ) (ε / (4*C))
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : δ ≤ 1/32 := min_le_left _ _
  have hb : δ * (4*C) ≤ ε := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right _ _)
  refine ⟨δ,hδ,by linarith only [ha],?_⟩
  filter_upwards [eventually_ge_atTop 16,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*C/ε)] with r hr he
  have hr' : (16:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith only [hr']
  have ho : (offset δ r : ℝ) ≤ δ * (2*r) + 1 := by
    unfold offset
    rw [Nat.cast_add, Nat.cast_one]
    have hf := Nat.floor_le (by positivity : 0 ≤ δ * (↑(2*r) : ℝ))
    push_cast at hf ⊢
    exact add_le_add_left hf _
  constructor
  · have h : 8 * (offset δ r : ℝ) ≤ r := by
      linarith only [ho,hr',mul_le_mul_of_nonneg_right ha hp.le]
    exact_mod_cast h
  · apply (div_le_iff₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_left ho hC.le, mul_le_mul_of_nonneg_right hb hp.le,
      (div_le_iff₀ hε).mp he]

theorem choose_rate (d : Ramp.Rate) (δ : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ r : ℕ in atTop, ∃ n : ℕ,
      Ramp.Ready d (2*r) δ (Ramp.ratio (2*r) n) ∧
      Ramp.ratio (2*r) n ^ (32*d.p) ≤ M ∧ d.limit (Ramp.ratio (2*r) n) ≤ ε := by
  obtain ⟨L,hL,hw,hC⟩ := ((eventually_ge_atTop d.H).and
    ((eventually_ge_atTop ((1/δ)^d.p)).and
      ((tendsto_rpow_atTop d.pos).eventually_ge_atTop (1024*d.C^2/ε)))).exists
  have hp : 0 < L := by linarith only [d.two,hL]
  refine ⟨(2*L)^(32*d.p), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop L,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2*L)^d.p)] with r hr he
  have hl : (r:ℝ) ≤ (↑(2*r):ℝ) := by exact_mod_cast (show r ≤ 2*r by omega)
  obtain ⟨n,hn,hu⟩ := Ramp.choose_ratio hp (hr.trans hl)
  have hk := hp.trans_le hn
  refine ⟨n,⟨hL.trans hn, (pow_le_pow_left₀ hk.le hu.le _).trans (he.trans hl),
    hw.trans hn⟩, pow_le_pow_left₀ hk.le hu.le _, ?_⟩
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hk d.α)).mpr
  rw [mul_comm ε]
  exact (div_le_iff₀ hε).mp (hC.trans (Real.rpow_le_rpow hp.le hn d.pos.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict
end

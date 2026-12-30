module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Order

/-! Regular tables of a paired grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}

private theorem scale_control {a B t : ℝ} {X : Observable} (ha : 0 < a) (hB : 0 ≤ B)
    (h : Posterior.Controlled ν a B X) (ht : |t| ≤ 2) :
    Posterior.Controlled ν (a / 4) (4 * B) (t • X) := by
  have ht' : t ^ 2 ≤ 4 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have hs : Integrable (fun σ => ((t • X) σ) ^ 2) ν.toMeasure := by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_pow] using! h.integrable_sq.const_mul (t ^ 2)
  have hd (σ : SpinConfiguration 2) :
      Real.exp (a / 4 * ((t • X) σ) ^ 2) ≤ Real.exp (a * X σ ^ 2) := by
    rw [Real.exp_le_exp,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hm := h.measurable.const_smul t
  have he := h.integrable_exp.mono_nonneg
    (f := fun σ => Real.exp (a / 4 * ((t • X) σ) ^ 2))
    (((hm.pow_const 2).const_mul _).exp.aestronglyMeasurable)
    (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall hd)
  refine ⟨hm, hs, ?_, he, (integral_mono he h.integrable_exp hd).trans
    (h.exp.trans (by linarith))⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h.sq (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ht' hB)

theorem regular_located (hν : Row β ν) (hc : N.Comparable)
    (ω : Sample) (i : Nets.Label) (S : Finset Nets.Label) (hi : i ∈ S)
    (r : ℕ) (z : Nets.Label → Point 2) :
    Grid.Regular β ν r (Nets.rate N.k W) (budget N.k W) (N.located W ν ω i S hi r z) := by
  have hB : 0 ≤ max 2 (Grid.Net.variancePrice W N.k) :=
    le_max_of_le_left (by norm_num)
  refine ⟨by simp [located], fun _ => Signal.field_dependsOn _ _ _, ?_, ?_⟩
  · intro μ hμ u
    have hx := (Grid.Window.controlled_channel W) hν N.hk (N.length_four u.1.val.1)
      (N.height_le ω u.1) hμ ω.1 (z u.1) none u.2
    simpa only [one_smul] using! scale_control (Signal.rate_pos _) hB hx
      (by norm_num : |(1 : ℝ)| ≤ 2)
  · intro j b a
    exact scale_control (Signal.rate_pos _) hB ((Grid.Window.controlled_channel W) hν N.hk
      (N.length_four j.val.1) (N.height_le ω j) (Or.inl rfl) ω.1 (z j) (some b) a)
      (N.factor_bound hc i j b)

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Nets.Label)

variable {ν r ω k} {S : Finset Nets.Label} {j : ↥S}

theorem survey_regular (hν : Row β ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Nets.Label) (S : Finset Nets.Label) (j : ↥S) :
    Grid.Regular β ν r (Nets.rate N.k W) (budget N.k W)
      (Grid.recenter (N.survey W ν r ω k S j) j) := by
  have h := (Nets.regular_located N) W hν hc ω k (insert k S) (Finset.mem_insert_self _ _) r (N.point ω)
  let e : ↥S → ↥(insert k S) := fun i => ⟨i.val, Finset.mem_insert_of_mem i.property⟩
  refine ⟨by simp [Grid.recenter], fun u => h.support (e u.1,u.2),
    fun μ hμ u => h.signal μ hμ (e u.1,u.2), fun i b a => h.velocity (e i) b a⟩

theorem survey_bound (hν : Row β ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Nets.Label) (S : Finset Nets.Label) (j : ↥S) :
    let T := N.survey W ν r ω k S j
    (∀ u, IsBoundedObservable (T.signal u)) ∧
      (∀ i b a, IsBoundedObservable (T.velocity i b a)) ∧
      (∀ u, DependsOn (T.signal u) (box r : Set Site)) := by
  have h := (Nets.survey_regular N) W hν hc r ω k S j
  refine ⟨fun u => ⟨(h.signal ν (Or.inl rfl) u).measurable, _,
    W.channel_bound ν r (by linarith [N.hk] : 1 ≤ (N.k : ℝ)) (N.length u.1.val.1)
      ω.1 (N.height_le ω u.1) (N.point ω u.1) none u.2⟩, ?_, h.support⟩
  intro i b a
  refine ⟨(h.velocity i b a).measurable, |N.factor k i b| *
    ((box r).card * (W.price N.k * Grid.normalization ν (N.length i.val.1))), ?_⟩
  intro σ
  simp only [survey,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (W.channel_bound ν r
    (by linarith [N.hk] : 1 ≤ (N.k : ℝ)) (N.length i.val.1) ω.1
    (N.height_le ω i) (N.point ω i) (some b) a σ) (abs_nonneg _)

theorem fullRead_eq (hν : Row β ν) (hc : N.Comparable) (p : Part)
    (r : ℕ) (ω : Sample) (k : Nets.Label) (S : Finset Nets.Label) (j : ↥S) :
    Grid.centered ν (Chain.fullRead (N.survey W ν r ω k S j) ν (N.depth k.1) p) =
      ∑ i : ↥S, Grid.centered ν (Grid.root ν (N.depth k.1) p (N.survey W ν r ω k S i)) := by
  obtain ⟨hS,hV,hs⟩ := (Nets.survey_bound N) W hν hc r ω k S j
  exact Chain.fullRead_centered (T := N.survey W ν r ω k S j) ν p
    (N.depth_one k.1) hS hV hs

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Nets.Label)
    (S : Finset Nets.Label) (i : ↥S)

variable {ν ω r k S}

theorem row_regular (hν : Row β ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Nets.Label) (S : Finset Nets.Label) (i : ↥S) :
    Grid.Regular β ν r (Nets.rate N.k W) (budget N.k W) (N.row W ν r ω k S i) :=
  (Nets.survey_regular N) W hν hc r ω k S i

theorem row_integrable (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (r : ℕ) (ω : Sample) (k : Nets.Label) (S : Finset Nets.Label) (i : ↥S) :
    Integrable (Grid.root ν (N.depth k.1) p (N.row W ν r ω k S i)) ν.toMeasure := by
  have h := (Nets.row_regular N) W hν hc r ω k S i
  exact ((h.root_lp (rate_pos W _) (budget_one W _) (N.depth_one k.1) (p := 1)
    le_rfl (Or.inl rfl) p).1).integrable (by norm_num)

theorem localRead_eq (hν : Row β ν) (p : Part)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) (hs : S ⊆ N.larger.cut ω k) (i : ↥S) :
    N.localRead W ν p ω S i = Grid.centered ν
      (Grid.root ν (N.depth k.1) p (N.subrow W ν r ω k S i)) := by
  rw [subrow,N.row_root]
  exact (Nets.read_survey N) W hν p hr ha (hs i.property) Finset.inter_subset_right
    (N.own ω S i).property

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

open Height.Distance

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    (ω : Sample) (k : Nets.Label) (a : Bool) (S : Finset Nets.Label) (i : ↥S)

variable {ν}

theorem layer_regular (hν : Row β ν) (hc : N.Comparable)
    (η : Height.Label) :
    Grid.Regular β ν r (Nets.rate N.k W) (budget N.k W) (N.layerRow W ν r ω k a S i η) := by
  rw [← N.row_replaceHeight]
  exact (Nets.row_regular N) W hν hc r _ k S i

theorem layer_root_integrable (hν : Row β ν) (hc : N.Comparable)
    (p : Part) :
    Integrable (fun z : Height.Label × SpinConfiguration 2 =>
      Grid.root ν (N.depth k.1) p (N.layerRow W ν r ω k a S i z.1) z.2)
      (Height.law.toMeasure.prod ν.toMeasure) := by
  have hm := (N.layer_plan W ν r ω k a S i (N.depth k.1)).root ν p
  let C := Grid.cost (Nets.rate N.k W) (budget N.k W) (N.depth k.1) ↥S
    (Grid.powerPrice (Nets.rate N.k W) (budget N.k W) 1)
  have hC : 0 ≤ C := Grid.cost_nonneg (rate_pos W _) (budget_one W _) (N.depth_one _) _
    (Grid.powerPrice_nonneg (rate_pos W _) (budget_one W _) 1)
  have hh (η) := ((Nets.layer_regular N) W r ω k a S i hν hc η).root_lp
    (rate_pos W _) (budget_one W _) (N.depth_one k.1) (p := 1) le_rfl (Or.inl rfl) p
  exact (Grid.joint_moment (F := fun η => Grid.root ν (N.depth k.1) p
    (N.layerRow W ν r ω k a S i η)) (π := Height.law.toMeasure) (μ := ν)
    (p := 1) le_rfl hC hm hh).1.integrable (by simp)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end

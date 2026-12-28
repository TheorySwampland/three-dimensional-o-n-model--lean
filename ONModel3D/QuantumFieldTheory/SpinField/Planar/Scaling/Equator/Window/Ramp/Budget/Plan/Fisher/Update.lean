module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Fresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Bayes
import Mathlib.Tactic.Ring

/-! # A Gaussian panel after a mixed history

The old posterior provides the prior for the next panel. The factor
depending only on its reports cancels from the normalized mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Budget.Trial
open Stress.Fixed.Construction.Posterior

def input (X : ℝ) (Y : Panel) (i : ↥Y.support × Fin 2) (σ : Channel.Field) :=
  Real.sqrt (Y.weight i.1.val / X) * Channel.signal i.1.val σ i.2

theorem continuous_input (X : ℝ) (Y : Panel) (i : ↥Y.support × Fin 2) :
    Continuous (input X Y i) :=
  continuous_const.mul ((continuous_apply i.2).comp (Channel.continuous_signal i.1.val))

theorem panel_preserving (Y : Panel) :
    MeasurePreserving (White.panel Y) White.noise (Heat.noise (↥Y.support × Fin 2)) :=
  (Window.Bridge.Layout.of_panel Y 1 (Subset.refl Y.support)).read_preserving

theorem panel_tags (Y : Panel) : Y.read.toRight = Window.Bridge.tags Y := by
  rw [← Window.Bridge.tags_read]
  ext j
  simp

theorem read_mem (Y : Panel) (i : ↥Y.support) : (i.val,Y.weight i.val) ∈ Y.read.toRight := by
  rw [panel_tags]
  exact mem_image_of_mem _ i.property

theorem site_mem {Y : Panel} {j : White.Tag} (hj : j ∈ Y.read.toRight) : j.1 ∈ Y.support := by
  rw [panel_tags] at hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact hi

theorem panel_report (X : ℝ) (Y : Panel) (p : Magnetic.Sample) (w : Noise) :
    White.panel Y (append X Y.read.toRight (p,w)).1.2 =
      Precision.report (input X Y) (p.1.1, White.panel Y w) := by
  funext i
  rw [Precision.report_apply]
  simp only [White.panel, append, refresh, renew, ite_eq_left (read_mem Y i.1)]
  rfl

private theorem panel_score (X : ℝ) (Y : Panel) (p : White.Sample) :
    Real.exp (∑ j ∈ Y.read.toRight, White.entry X j p) =
      Real.exp ((∑ i, White.panel Y p.2 i ^ 2) / 2) *
      likelihood (input X Y) (White.panel Y p.2) p.1 := by
  have hs : ∑ j ∈ Y.read.toRight, White.entry X j p =
      ∑ i, (input X Y i p.1 * White.panel Y p.2 i - input X Y i p.1 ^ 2 / 2) := by
    rw [panel_tags, Window.Bridge.tags, sum_image, ← sum_attach, attach_eq_univ,
      Fintype.sum_prod_type]
    · rfl
    · intro i _ k _ he
      exact congrArg Prod.fst he
  rw [hs, likelihood, ← Real.exp_add, neg_div, sum_div, sum_div, ← sum_neg_distrib,
    ← sum_add_distrib]
  apply congrArg Real.exp
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem updated_weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (Y : Panel)
    {D : Finset White.Tag} (A : Finset Magnetic.Tag)
    (hd : Disjoint D Y.read.toRight) {p q : Magnetic.Sample} (hs : p.1.1 = q.1.1)
    (hw : ∀ j ∈ D, p.1.2 j = q.1.2 j) (hb : p.2 = q.2) :
    Magnetic.weight ν X U (D ∪ Y.read.toRight) A q =
      Real.exp ((∑ i, White.panel Y q.1.2 i ^ 2) / 2) *
        (Magnetic.weight ν X U D A p * likelihood (input X Y) (White.panel Y q.1.2) p.1.1) := by
  have he : ∑ j ∈ D, White.entry X j q.1 = ∑ j ∈ D, White.entry X j p.1 :=
    sum_congr rfl fun j hj => White.entry_on (congrFun hs.symm _) (hw j hj).symm
  have ha : Magnetic.factor A q = Magnetic.factor A p := by
    simp only [Magnetic.factor, Magnetic.channel, hs, hb]
  rw [Magnetic.weight, White.weight, sum_union hd, Real.exp_add, he, panel_score, ha,
    Magnetic.weight, White.weight, hs]
  ring

theorem updated_mean (ν : Channel.State) (X : ℝ) (U J : Finset Site) (Y : Panel)
    {D : Finset White.Tag} (A : Finset Magnetic.Tag)
    (hd : Disjoint D Y.read.toRight) (p q : Magnetic.Sample)
    (hs : ∀ η, fillRegion (U \ J) p.1.1 η = fillRegion (U \ J) q.1.1 η)
    (hw : ∀ j ∈ D, p.1.2 j = q.1.2 j) (hb : p.2 = q.2)
    {f : Channel.Field → ℝ} (hf : Measurable f) :
    (∫ σ, f σ ∂(Magnetic.state ν X U J (D ∪ Y.read.toRight) A q).toMeasure) =
      ∫ σ, f σ ∂Precision.post (Magnetic.state ν X U J D A p) (input X Y)
        (White.panel Y q.1.2) := by
  let y := White.panel Y q.1.2
  let C := Real.exp ((∑ i, y i ^ 2) / 2)
  have hm (i) := (continuous_input X Y i).measurable
  have hl := measurable_likelihood hm y
  have hfl : Measurable (fun σ => f σ * likelihood (input X Y) y σ) := hf.mul hl
  have hc : C ≠ 0 := (Real.exp_pos _).ne'
  have he (η : Pattern 2 (U \ J)) :
      Magnetic.weight ν X U (D ∪ Y.read.toRight) A (Magnetic.fill (U \ J) (q,η)) =
        C * (Magnetic.weight ν X U D A (Magnetic.fill (U \ J) (p,η)) *
          likelihood (input X Y) y (fillRegion (U \ J) p.1.1 η)) :=
    updated_weight ν X U Y A hd (p := Magnetic.fill (U \ J) (p,η))
      (q := Magnetic.fill (U \ J) (q,η)) (hs η) hw hb
  rw [Precision.integral_post _ hm, posterior, Magnetic.state_average _ _ _ _ _ _ _ hf,
    Magnetic.state_average _ _ _ _ _ _ _ hfl, Magnetic.state_average _ _ _ _ _ _ _ hl,
    div_div_div_cancel_right₀ (Magnetic.density_pos ..).ne']
  unfold Magnetic.density
  simp only [he, ← hs, mul_assoc, integral_const_mul, mul_div_mul_left _ _ hc]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun η => by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Repair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Rebase

/-! Transfer the neutral finite approximation under the smaller
redraw, then change the reference for all the remaining sectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}
  {H J K : ι → Set Site}

theorem StepDensity.redraw [∀ i, IsFiniteMeasure (η i)]
    (ht : StepDensity h l j g B D (fun i => replaced (B i) (K i)) η)
    (hS : IsRawField S) (hl : g.On L) (hp : g.Predicts J)
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i)) :
    StepDensity h l j g B D (fun i => replaced (B i) (K i))
      (fun i => resample (η i) (H i) (J i)) := by
  have hg : g.On D := fun k =>
    ((hl k).and hr).mono fun _ hi => hi.1.mono hi.2.patch
  refine StepDensity.limit fun ε hε => ?_
  obtain ⟨C,hc,m,hm,he⟩ := ht _ hε
  have hw : 0 < (ENNReal.ofReal C).toReal := by rwa [ENNReal.toReal_ofReal hc.le]
  have hv (i) := average_valid (H i) (J i) (hm.valid hS i)
  have ha := (hm.average_approx hS hl hp hr).density hS hv hg
    (hr.mono fun _ hi => hi.remote)
  refine ⟨_,ha.weight hw,?_⟩
  filter_upwards [hr,he] with i hi hi' X hx hd
  rw [integral_resample _ _ _ hx,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal hc.le,loaded_integral _ (hv i),
    ← hi.exchange hi'.1 hx hi'.2.1 hd]
  exact hi'.2.2 _ (average_valid _ _ hx) (hi.scope hd)

theorem LowRank.shrink {Γ : Type*} [Zero Γ] {V : ι → Γ → ProbabilityMeasure Spin}
    (hS : IsRawField S) (hl : g.On L) (hp : g.Predicts J)
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i))
    (h₀ : ∀ i, (V i 0).toMeasure = vacuum)
    (hu : ∀ k, LowRank h l j g L B D (fun i => replaced (B i) (K i))
      (fun i => (V i k).toMeasure))
    (hd : ∀ k, Dominates l D (fun i => replaced (H i) (J i))
      (fun i => (V i k).toMeasure)) :
    ∀ k, StepDensity h l j g B D (fun i => replaced (H i) (J i))
      (fun i => (V i k).toMeasure) := by
  have hv : Dominates l L (fun _ => vacuum) (fun i => replaced (B i) (K i)) := by
    intro ε hε
    exact ⟨ε,hε,hr.mono fun _ hi _ hx hs => (redrawn hi.outside.le hx hs).trans_lt⟩
  have he (k) := (hu k).density hS hl (hr.mono fun _ hi => hi.patch)
    (hr.mono fun _ hi => hi.remote) hv
  have hz := (he 0).redraw hS hl hp hr
  simp only [h₀] at hz
  exact fun k => (he k).rebase hz (hd k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

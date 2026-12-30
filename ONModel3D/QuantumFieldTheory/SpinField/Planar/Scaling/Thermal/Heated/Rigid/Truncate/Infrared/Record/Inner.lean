module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Fraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Aligned
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Sample

/-! A dilated magnetic test has bounded prediction at its own observation width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open Horizon.Plane (innerWord)
open Horizon.Scale (gibbs_reader)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Finset

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)

def innerTest (a : Word) {t : ℝ} (ht : UnitRadius t) (i : ℕ) : Observable :=
  energy Δ a.length t • m.sample r (innerWord ht a) (m.round (innerWord ht a)) i

theorem inner_continuous (a : Word) {t : ℝ} (ht : UnitRadius t) (i : ℕ) :
    Continuous (m.innerTest r a ht i) :=
  (m.continuous_sample r _ _ i).const_smul _

include hd in
theorem inner_bound (a : Word) :
    ∃ B > (0:ℝ), ∀ t : ℝ, ∀ ht : UnitRadius t, ∀ᶠ i in atTop,
      DependsOn (m.innerTest r a ht i) (box (m.innerWidth t i) : Set Site) ∧
        high (m.β i) 128 (m.innerTest r a ht i) (m.innerWidth t i) ≤ B := by
  obtain ⟨q,hq,hw⟩ := m.inner_windows a
  obtain ⟨A,hA,hb⟩ := m.uniform_arm r hd hq
  refine ⟨A^a.length,by positivity,fun t ht => ?_⟩
  filter_upwards [hw t ht,hb t ht.1] with i hi hB
  let x : Fin a.length → Site := m.round (innerWord ht a) i
  let s := ⌊q*t*m.u i⌋₊
  let L := m.innerWidth t i
  let F (j : Fin a.length) := t^Δ • m.spin r i (a.label j)
  have hc (j) : Continuous (F j) :=
    (show Continuous (m.spin r i (a.label j)) by unfold spin; fun_prop).const_smul _
  have hclear : Dose.Prediction.Clear x (fun _ => s) univ := hi.2.1
  have hfit (j) : move (x j) (box (s-1)) ⊆ box (L-1) := hi.2.2 j
  have hl (j) : DependsOn (F j) (box s : Set Site) := by
    intro τ ζ he
    simp only [F,spin,Pi.smul_apply,he 0 (mem_box_norm.mpr (by simp))]
  have he : m.innerTest r a ht i = fun τ => ∏ j, F j (moveSpin (x j) τ) := by
    funext τ
    simp only [F,Pi.smul_apply,smul_eq_mul,spin,moveSpin,add_zero,prod_mul_distrib,prod_const,
      card_univ,Fintype.card_fin,innerTest,sample,Heat.Component.test,energy]
    rfl
  have hfb (j : Fin a.length) (σ : SpinConfiguration 2) :
      |gibbsAverage (m.β i) (box (s-1)) (F j) σ| ≤ A := by
    have hspin : Continuous (m.spin r i (a.label j)) := by unfold spin; fun_prop
    unfold F
    rw [(gibbs_reader (m.β i) (s-1) σ).smul _ _ hspin,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    refine (mul_le_mul_of_nonneg_left (m.spin_wall r i s _ σ)
      (Real.rpow_nonneg ht.1.le _)).trans ?_
    rw [← mul_assoc]
    exact hB
  constructor
  · intro σ τ h
    rw [innerTest,Pi.smul_apply,Pi.smul_apply]
    refine congrArg (fun z : ℝ => energy Δ a.length t • z) ?_
    unfold sample Heat.Component.test
    exact prod_congr rfl fun j _ => by rw [h _ (hi.1 j)]
  refine Probe.high_uniform (by decide) fun σ => ?_
  rw [he,(gibbs_reader (m.β i) (L-1) σ).walls hclear hfit hc hl univ]
  unfold gibbsAverage
  have hv (τ : SpinConfiguration 2) :
      |∏ j, Heated.Insertion.walls (m.β i) (fun _ => s) F univ j
        (moveSpin (x j) τ)| ≤ A^a.length := by
    rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_) :
      _ ≤ ∏ _j : Fin a.length, A).trans_eq (by simp)
    rw [Heated.Insertion.walls,ite_eq_left (mem_univ _)]
    exact hfb _ _
  simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := (updateLaw (m.β i) (box (L-1)) σ).toMeasure)
      (f := fun τ => ∏ j, Heated.Insertion.walls (m.β i) (fun _ => s) F univ j
        (moveSpin (x j) τ)) (C := A^a.length) (.of_forall fun τ =>
          (Real.norm_eq_abs _).trans_le (hv τ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
end

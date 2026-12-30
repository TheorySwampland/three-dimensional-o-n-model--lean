module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Coefficient
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Separated samples have bounded conditional expectations on the observation wall. -/

public section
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

open Finset
open Dose.Prediction (Clear)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Horizon.Scale (gibbs_reader)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {a : Word} {x : ℕ → Fin a.length → Site}

include hd in
theorem sample_bounded (hx : m.Tracks a x) :
    ∃ A > (0:ℝ), ∀ᶠ i in atTop,
      DependsOn (m.sample r a x i) (box (2*m.u i) : Set Site) ∧
      ∀ L : ℕ, 2*m.u i ≤ L → ∀ σ,
        |gibbsAverage (m.β i) (box (L-1)) (m.sample r a x i) σ| ≤ A := by
  obtain ⟨δ,hδ,hδ',hs⟩ := Heated.Insertion.spaced_moving m.pos a.distinct
    (fun j => (Collision.norm_le_radius _).trans_lt (a.inside j))
  let q := δ/20
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨A,hA,hb⟩ := m.spin_bound r hd hq
  refine ⟨A^a.length,by positivity,?_⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hq
  filter_upwards [hs (fun i j => (x i j,0)) hx,hb,
    m.late.eventually (ht.eventually_ge_atTop 1)] with i hi hB hi'
  have hz (j) : x i j ∈ box (m.u i) := hi.1 j
  constructor
  · intro σ τ he
    unfold sample Heat.Component.test
    exact prod_congr rfl fun j _ => by rw [he _ (Cut.box_subset (by omega) (hz j))]
  intro L hL σ
  let s := ⌊q * (m.u i:ℝ)⌋₊
  have hr : (s:ℝ) ≤ q * m.u i := Nat.floor_le (by positivity)
  have h₀ : 0 < s := Nat.floor_pos.mpr hi'
  have hqδ : δ * m.u i = 20 * (q * m.u i) := by unfold q; ring
  have hδR : δ * m.u i ≤ m.u i := mul_le_of_le_one_left (by positivity) hδ'
  have hs' : s ≤ m.u i := Nat.cast_le.mp (by linarith only [hr,hi',hqδ,hδR] :
    (s:ℝ) ≤ m.u i)
  have hclear : Clear (x i) (fun _ => s) univ := by
    intro j _
    refine ⟨h₀,fun l hj => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (hi.2 j l hj)
    linarith only [hr,hi',hqδ]
  have hfit (j) : move (x i j) (box (s-1)) ⊆ box (L-1) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    refine mem_box_norm.mpr ((norm_add_le _ _).trans
      ((add_le_add (mem_box_norm.mp (hz j)) (mem_box_norm.mp hv)).trans ?_))
    exact_mod_cast (by omega : m.u i + (s-1) ≤ L-1)
  let F j := m.spin r i (a.label j)
  have hc (j) : Continuous (F j) := by unfold F spin; fun_prop
  have hl (j) : DependsOn (F j) (box s : Set Site) := by
    intro τ ζ he
    simp only [F,spin,he 0 (mem_box_norm.mpr (by simp))]
  have he : m.sample r a x i = fun τ => ∏ j, F j (moveSpin (x i j) τ) := by
    funext τ
    simp only [sample,Heat.Component.test,F,spin,moveSpin,add_zero]
  rw [he,(gibbs_reader (m.β i) (L-1) σ).walls hclear hfit hc hl univ]
  unfold gibbsAverage
  have hv (τ : SpinConfiguration 2) :
      |∏ j, Heated.Insertion.walls (m.β i) (fun _ => s) F univ j
        (moveSpin (x i j) τ)| ≤ A^a.length := by
    rw [Finset.abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_) :
      _ ≤ ∏ _j : Fin a.length, A).trans_eq (by simp)
    rw [Heated.Insertion.walls,ite_eq_left (mem_univ _)]
    exact hB _ _
  simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := (updateLaw (m.β i) (box (L-1)) σ).toMeasure)
      (f := fun τ => ∏ j, Heated.Insertion.walls (m.β i) (fun _ => s) F univ j
        (moveSpin (x i j) τ)) (C := A^a.length) (.of_forall fun τ =>
          (Real.norm_eq_abs _).trans_le (hv τ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Moving magnetic point samples in an observation box whose size
tends to infinity but is negligible in the units of heating.
For separated sites the sample has a uniform bound after one
Gibbs update of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage prediction)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

structure Scale (ν : Collision.State) (S : LatticeFamily) (hS : IsRawField S)
    (p : RealTest) (Q : FieldLaw 2) where
  base : Heated.Insertion.Base ν S hS p
  u : ℕ → ℕ
  n : ℕ → ℕ
  pos : ∀ i, 0 < u i
  heat : ∀ i, 0 < n i
  mesh : base.Mesh Q u pos
  small : Tendsto (fun i => (u i:ℝ) / n i) atTop (𝓝 0)

namespace Scale

variable (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)

def β (i : ℕ) := temperature betaChi (Unit.T ν) (m.n i) 1

def law (i : ℕ) := Reheat.row (Unit.T ν) 1 (m.n i)

def unit (i : ℕ) := (Dose.Sphere.unit r ν S p (reciprocal (m.u i) (m.pos i))).val

def atSite (i : ℕ) := position (reciprocal (m.u i) (m.pos i))

theorem late : Tendsto m.u atTop atTop := m.mesh.1.tendsto_atTop

theorem rows : ∀ᶠ i in atTop, Row (m.β i) (m.law i) := by
  obtain ⟨s,hs,hb⟩ := Tangent.small_temp m.base m.pos m.heat m.small
  filter_upwards [Tangent.ambient_row m.base m.mesh hs,hb] with i hi hi'
  exact ⟨by rw [β,← hi']; exact hi.band,rfl⟩

def Tracks (a : Word) (x : ℕ → Fin a.length → Site) : Prop :=
  Tendsto (fun i => m.atSite i ∘ x i) atTop (𝓝 a.point)

def round (a : Word) (i : ℕ) := Collision.cell (reciprocal (m.u i) (m.pos i)) ∘ a.point

theorem tracks_round (a : Word) : m.Tracks a (m.round a) :=
  Equator.Magnetic.rounded_limit (vanishing_reciprocal m.mesh.1 m.pos) tendsto_const_nhds

def sample (a : Word) (x : ℕ → Fin a.length → Site) (i : ℕ) : Observable :=
  Heat.Component.test (m.unit r i) a.label (x i)

theorem continuous_sample (a : Word) (x : ℕ → Fin a.length → Site) (i : ℕ) :
    Continuous (m.sample r a x i) := by
  unfold sample Heat.Component.test
  fun_prop

private theorem gibbs_reader (β : ℝ) (L : ℕ) (σ : SpinConfiguration 2) :
    Reader β L (fun X => gibbsAverage β (box L) X σ) where
  add _ _ hX hY := integral_add ((IsBoundedObservable.of_continuous hX).integrable _)
    ((IsBoundedObservable.of_continuous hY).integrable _)
  smul a X _ := integral_const_mul a X
  update _ he _ hc := congrFun (Detect.gibbsAverage_tower he
    (.of_continuous hc)) σ

open Finset
open Dose.Prediction (Clear)

private theorem spin_bound {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, ∀ s : ℕ, q * m.u i ≤ s →
      ∀ (j : Fin 2) (σ : SpinConfiguration 2),
      |gibbsAverage (m.β i) (box (s-1)) (Exterior.spin ν S p (m.u i) (m.pos i) j) σ| ≤ A := by
  obtain ⟨A,hA,h⟩ := Heated.Insertion.arm_fraction m.base.free hS m.base.nonzero m.base.oneArm hq hq'
  refine ⟨A,hA,?_⟩
  filter_upwards [m.rows,m.late.eventually h] with i hi hj s hs j σ
  have hz : (0 : Site) ∈ box (s-1) := mem_box_norm.mpr (by simp)
  refine (Heated.Insertion.spin_wall hi.pos.le (m.pos i) j σ).trans ?_
  apply le_of_sq_le_sq _ hA.le
  have hn := Dose.arm_nonneg hi.pos.le hz
  have hm := Dose.arm_mono hi.pos.le hi.le hz
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hm 2) (sq_nonneg _)).trans
    (hj (m.pos i) s hs)

variable {a : Word} {x : ℕ → Fin a.length → Site}

theorem sample_bounded (hx : m.Tracks a x) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop,
      DependsOn (m.sample r a x i) (box (2*m.u i) : Set Site) ∧
      ∀ L : ℕ, 2*m.u i ≤ L → ∀ σ,
        |gibbsAverage (m.β i) (box (L-1)) (m.sample r a x i) σ| ≤ A := by
  obtain ⟨δ,hδ,hδ',hs⟩ := Heated.Insertion.spaced_moving m.pos a.distinct
    (fun j => (Collision.norm_le_radius _).trans_lt (a.inside j))
  let q := δ/20
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨A,hA,hb⟩ := m.spin_bound hq (by unfold q; linarith only [hδ'])
  have hp : 0 < r.unit.val := r.unit.property
  refine ⟨r.unit.val^a.length * A^a.length,by positivity,?_⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hq
  filter_upwards [hs (fun i j => (x i j,0)) hx,hb,
    m.late.eventually (ht.eventually_ge_atTop 1)] with i hi hB hi'
  have hz (j) : x i j ∈ box (m.u i) := hi.1 j
  constructor
  · intro σ τ he
    unfold sample Heat.Component.test
    exact prod_congr rfl fun j _ => by rw [he _ (Cut.box_subset (by omega) (hz j))]
  intro L hL σ
  let s := ⌈q * (m.u i:ℝ)⌉₊
  have hr₁ : q * m.u i ≤ s := Nat.le_ceil _
  have hr₂ : (s:ℝ) ≤ q * m.u i + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h₀ : 0 < s := Nat.cast_pos.mp (zero_lt_one.trans_le (hi'.trans hr₁))
  have hqδ : δ * m.u i = 20 * (q * m.u i) := by unfold q; ring
  have hδR : δ * m.u i ≤ m.u i := mul_le_of_le_one_left (by positivity) hδ'
  have hs' : s ≤ m.u i := Nat.cast_le.mp (by linarith only [hr₂,hi',hqδ,hδR] :
    (s:ℝ) ≤ m.u i)
  have hclear : Clear (x i) (fun _ => s) univ := by
    intro j _
    refine ⟨h₀,fun l hj => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (hi.2 j l hj)
    linarith only [hr₂,hi',hqδ]
  have hfit (j) : move (x i j) (box (s-1)) ⊆ box (L-1) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    refine mem_box_norm.mpr ((norm_add_le _ _).trans
      ((add_le_add (mem_box_norm.mp (hz j)) (mem_box_norm.mp hv)).trans ?_))
    exact_mod_cast (by omega : m.u i + (s-1) ≤ L-1)
  let F j := Exterior.spin ν S p (m.u i) (m.pos i) (a.label j)
  have hc (j) : Continuous (F j) := by unfold F Exterior.spin; fun_prop
  have hd (j) : DependsOn (F j) (box s : Set Site) := by
    intro τ ζ he
    simp only [F,Exterior.spin,he 0 (mem_box_norm.mpr (by simp))]
  let X : Observable := fun τ => ∏ j, F j (moveSpin (x i j) τ)
  have hX : Continuous X := continuous_finsetProd _ fun j _ => (hc j).comp (continuous_move _)
  have he : m.sample r a x i = r.unit.val^a.length • X := by
    funext τ
    simp only [sample,Heat.Component.test,unit,Dose.Sphere.unit,mul_assoc,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,Pi.smul_apply,smul_eq_mul,X,F,Exterior.spin,moveSpin,
      add_zero]
  let l : Observable → ℝ := fun X => gibbsAverage (m.β i) (box (L-1)) X σ
  have hl : Reader (m.β i) (L-1) l := gibbs_reader _ _ _
  change |l (m.sample r a x i)| ≤ _
  rw [he,hl.smul _ _ hX,abs_mul,abs_of_pos (pow_pos hp _)]
  unfold X
  rw [hl.walls hclear hfit hc hd univ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold l gibbsAverage
  have hv (τ : SpinConfiguration 2) :
      |∏ j, Heated.Insertion.walls (m.β i) (fun _ => s) F univ j
        (moveSpin (x i j) τ)| ≤ A^a.length := by
    rw [Finset.abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_) :
      _ ≤ ∏ _j : Fin a.length, A).trans_eq (by simp)
    rw [Heated.Insertion.walls,ite_eq_left (mem_univ _)]
    exact hB s hr₁ _ _
  simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := (updateLaw (m.β i) (box (L-1)) σ).toMeasure)
      (f := fun τ => ∏ j, Heated.Insertion.walls (m.β i) (fun _ => s) F univ j
        (moveSpin (x i j) τ)) (C := A^a.length) (.of_forall fun τ =>
          (Real.norm_eq_abs _).trans_le (hv τ))

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end

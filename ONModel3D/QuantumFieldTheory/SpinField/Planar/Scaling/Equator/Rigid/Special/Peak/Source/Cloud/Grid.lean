module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read a finite word on the free lattice. A site with a wall
of radius below five is kept in the exterior factor. Such sites
can coincide and require only a bound on their absolute values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile (amp amp_pos)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Hole Packing Rate bundle)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

structure Quote (C : ℝ) (q : ℕ) (X : Observable) (M : ℝ) : Prop where
  bounded : IsBoundedObservable X
  support : DependsOn X (QFTModel.ONModel3D.box q : Set Site)
  wall : 5 ≤ q → C * prediction X q ≤ M
  small : q < 5 → ∀ σ, |X σ| ≤ M

variable {F : Frame} {C M : ℝ} {m : ℕ} {x : Fin m → Site} {q : Fin m → ℕ}
    {X : Fin m → Observable} {B : Fin m → ℝ}

theorem free_read (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hC : Rate C)
    {s : Finset (Fin m)} {b : Fin m → Hole} {D S : Finset Site}
    (hp : Packing D S b s) {H : Observable} (hh : IsBoundedObservable H)
    (hs : DependsOn H (S : Set Site)) (hm : ∀ σ, |H σ| ≤ M) :
    |∫ σ, bundle b s H σ ∂F.ν.toMeasure| ≤ (∏ i ∈ s, C * (b i).charge) * M := by
  have hf : CompactSource 0 := ⟨integrable_zero _ _ _, by simp [HasCompactSupport]⟩
  have he := Frame.read_bounded hν hρ hf hf le_rfl le_rfl hC hp
    (fun _ _ _ => by simp [Frame.site]) hh hs hm
  simpa [Frame.read, Frame.mass, Frame.weight, Frame.field] using he

def distant (F : Frame) (x : Fin m → Site) (q : Fin m → ℕ) :=
  ∀ i j, i ≠ j → 5 ≤ q i →
    8 * ((q i : ℝ) + q j) < dist (F.position (x i)) (F.position (x j)) * exp F.t

def region (x : Fin m → Site) (q : Fin m → ℕ) (i : Fin m) :=
  move (x i) (QFTModel.ONModel3D.box (8*q i))

theorem distant.disjoint (h : distant F x q) (i j : Fin m) (hne : i ≠ j) (hq : 5 ≤ q i) :
    Disjoint (region x q i) (region x q j) := by
  refine Finset.disjoint_left.mpr fun z hi hj => ?_
  have ha := (F.moved_iff _ _ _).mp hi
  have hb := (F.moved_iff _ _ _).mp hj
  push_cast at ha hb
  rw [dist_comm] at ha
  have hh := mul_le_mul_of_nonneg_right (dist_triangle (F.position (x i))
    (F.position z) (F.position (x j))) (exp_pos F.t).le
  linarith only [ha, hb, hh, h i j hne hq]

def chamber (x : Fin m → Site) (q : Fin m → ℕ) (s : Finset (Fin m)) :=
  s.biUnion (region x q)

theorem group_local (h : ∀ i, Quote C (q i) (X i) (B i)) (x : Fin m → Site)
    (s : Finset (Fin m)) :
    DependsOn (Transfer.group X x s) (chamber x q s : Set Site) := by
  intro σ τ he
  refine Finset.prod_congr rfl fun i hi => (h i).support fun z hz => ?_
  refine he (x i + z) (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)
  exact (mem_move _ _).mpr (Critical.Cut.box_subset (by omega : q i ≤ 8*q i) hz)

theorem grid_price (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hC : Rate C)
    (ha : distant F x q) (h : ∀ i, Quote C (q i) (X i) (B i)) :
    |Transfer.productWord F.ν X x| ≤ ∏ i, B i := by
  let s := Finset.univ.filter fun i => 5 ≤ q i
  have hs (i) : i ∈ s ↔ 5 ≤ q i := by simp [s]
  have ht (i) : i ∈ sᶜ ↔ q i < 5 := by simp [hs]
  let b (i : Fin m) : Hole := ⟨x i, max (q i) 5, X i, le_max_right .., (h i).bounded,
    dependsOn_box_mono (le_max_left ..) (h i).support⟩
  have hg (i) (hi : i ∈ s) : (b i).guard = region x q i := by
    simp only [b, Hole.guard, region, max_eq_left ((hs i).mp hi)]
  have hp : Packing (chamber x q Finset.univ) (chamber x q sᶜ) b s := by
    refine ⟨fun z hz => ?_,
      fun i hi => ?_, fun i hi => ?_, fun i hi j hj hn => ?_⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
    · rw [hg i hi]
      exact fun _ he => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩
    · rw [hg i hi, disjoint_comm]
      refine Finset.disjoint_left.mpr fun z hz hz' => ?_
      obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.mp hz'
      exact Finset.disjoint_left.mp (ha.disjoint i j (by
        rintro rfl; exact (Finset.mem_compl.mp hj) hi) ((hs i).mp hi)) hz hj'
    · rw [hg i hi, hg j hj]
      exact ha.disjoint i j hn ((hs i).mp hi)
  have hm (σ) : |Transfer.group X x sᶜ σ| ≤ ∏ i ∈ sᶜ, B i := by
    rw [Transfer.group, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i hi => (h i).small ((ht i).mp hi) _)
  have he := free_read hν hρ hC hp (Transfer.group_bounded (fun i => (h i).bounded) x _)
    (group_local h x _) hm
  have hu (σ) : bundle b s (Transfer.group X x sᶜ) σ = Transfer.group X x Finset.univ σ :=
    Finset.prod_mul_prod_compl s (fun i => X i (moveSpin (x i) σ))
  simp only [hu] at he
  refine he.trans ?_
  rw [← Finset.prod_mul_prod_compl s B]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
    (fun i _ => mul_nonneg hC.pos.le (b i).charge_nonneg) (fun i hi => ?_))
    ((abs_nonneg _).trans (hm (exterior 0)))
  simpa only [Hole.charge, b, max_eq_left ((hs i).mp hi)] using! (h i).wall ((hs i).mp hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end

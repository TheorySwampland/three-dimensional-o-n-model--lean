module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Column
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The sites of a translated table can be chosen to implement exactly a
lattice translation. On disjoint sets one choice can realize two tables
simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Network.Eliminate.Origin.Cap.Traction (Templates SpinTwo scaled scaled_ball seed_compare)
open Selection.Letter.Packet.Field.Radial (System)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Critical.Interaction (Scales)
open Planar.Stress (position)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

namespace Grid

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {π ϖ : ℕ → Location → Site} {v : Location} {d : ℕ → Site} {S T : Table}
    {A B : Set Location}

def displaced (π : ℕ → Location → Site) (v : Location) (d : ℕ → Site) (i : ℕ) (x : Location) : Site :=
  d i + π i (x - v)

theorem follows_displaced (hπ : g.Follows π)
    (hd : Tendsto (fun i => position (g.a i) (d i)) atTop (𝓝 v)) :
    g.Follows (displaced π v d) := by
  intro x _
  have h := hd.add (hπ (x-v) (Set.mem_univ _))
  rw [add_sub_cancel] at h
  refine h.congr fun i => ?_
  funext j
  simp only [displaced,position,Pi.add_apply,Int.cast_add,mul_add]

theorem displaced_read (π : ℕ → Location → Site) (v : Location) (d : ℕ → Site) (Z : Table) (i : ℕ) :
    g.read (displaced π v d) (Table.place v Z) i =
      fun σ => g.read π Z i (StatisticalMechanics.shift (d i) σ) := by
  funext σ
  rw [read,Table.place,sample_push,read]
  have he : displaced π v d i ∘ (fun x => x + v) = (fun u => d i + u) ∘ π i := by
    funext x
    simp only [Function.comp_apply,displaced,add_sub_cancel_right]
  rw [he]
  rfl

/-- Choose sites for two disjoint sets independently. -/
theorem combine (hπ : g.Follows π) (hϖ : g.Follows ϖ) (hS : S ∈ Clean A) (hT : T ∈ Clean B)
    (hAB : Disjoint A B) :
    ∃ χ, g.Follows χ ∧ (∀ i, g.read χ S i = g.read π S i) ∧ ∀ i, g.read χ T i = g.read ϖ T i := by
  classical
  let χ (i : ℕ) (x : Location) := if x ∈ A then π i x else ϖ i x
  refine ⟨χ,fun x hx => ?_,fun i => sample_congr hS fun _ h => ite_eq_left h,
    fun i => sample_congr hT fun _ h => ite_eq_right (fun ha => Set.disjoint_left.mp hAB ha h)⟩
  by_cases h : x ∈ A
  · simpa only [χ,ite_eq_left h] using hπ x hx
  · simpa only [χ,ite_eq_right h] using hϖ x hx

/-- Lattice levels counted in transfer steps track the given physical height. -/
theorem track_time {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i => position (g.a i) (lift (2*count t s i))) atTop (𝓝 (s • QFTInfra.CFT.axis 0)) := by
  have he := Real.tendsto_exp_atTop.comp g.speed
  have h : Tendsto (fun i => (count t s i : ℝ) / (Real.exp (t i) / 2)) atTop (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop (R := ℝ) hs).comp (he.atTop_div_const zero_lt_two)).congr
      fun i => by simp only [Function.comp_apply,count,Energy.ticks,mul_comm s]
  refine (h.smul_const (QFTInfra.CFT.axis 0 : Location)).congr fun i => ?_
  funext j
  by_cases hj : j = 0
  · subst j
    simp only [position,g.scale,lift,Pi.smul_apply,smul_eq_mul,QFTInfra.CFT.axis,Pi.single_eq_same,mul_one]
    push_cast
    field_simp
  · simp [position,lift,QFTInfra.CFT.axis,hj]

/-- The spatial and time shifts with negative sign. -/
theorem track_neg (hd : Tendsto (fun i => position (g.a i) (d i)) atTop (𝓝 v)) :
    Tendsto (fun i => position (g.a i) (-d i)) atTop (𝓝 (-v)) := by
  refine hd.neg.congr fun i => ?_
  funext j
  simp [position]

/-- One choice of sites realizes both orders of the small time separation. -/
theorem track_pair {s : ℝ} (hs : 0 < s) (hZ : S ∈ Clean (ball 0 s)) :
    ∃ χ, g.Follows χ ∧
      (∀ i, g.read χ (Table.place (-(s • QFTInfra.CFT.axis 0)) S) i = below (g.read g.cell S i) (2*count t s i)) ∧
      ∀ i, g.read χ (Table.place (s • QFTInfra.CFT.axis 0) S) i = above (g.read g.cell S i) (2*count t s i) := by
  let v := s • (QFTInfra.CFT.axis 0 : Location)
  let d (i : ℕ) := lift (2*count t s i)
  have hd : Tendsto (fun i => position (g.a i) (d i)) atTop (𝓝 v) := g.track_time hs.le
  have hb (x : Location) (hx : x ∈ ball 0 s) : |x 0| < s :=
    (norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx)
  have hsep : Disjoint ((fun x => x + -v) '' ball 0 s) ((fun x => x + v) '' ball 0 s) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have h := congrFun he 0
    simp only [Pi.add_apply,Pi.neg_apply,v,Pi.smul_apply,QFTInfra.CFT.axis,Pi.single_eq_same,smul_eq_mul,mul_one] at h
    linarith only [h,(abs_lt.mp (hb x hx)).2,(abs_lt.mp (hb y hy)).1]
  obtain ⟨χ,hχ,h₁,h₂⟩ := g.combine (g.follows_displaced g.follows_cell (g.track_neg hd))
    (g.follows_displaced g.follows_cell hd) (clean_place (-v) hZ) (clean_place v hZ) hsep
  exact ⟨χ,hχ,fun i => (h₁ i).trans (g.displaced_read _ _ _ _ i),
    fun i => (h₂ i).trans (g.displaced_read _ _ _ _ i)⟩

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end

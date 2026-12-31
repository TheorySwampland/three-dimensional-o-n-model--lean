module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Experiment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Independent boxes with radii and displacements converging
along the observation ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote

open QFTInfra.Foundation Critical Filter MeasureTheory NonGaussian Metric
open Planar.Stress (position)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg tendsto_radius_steps)
open Planar.Stress.Fixed.Construction (boxWord dist_position_le)
open Planar.Stress.Fixed.Gap.Compact (ApartAt)
open Mobius Mobius.Table
open Selection.Threshold (Fiber)
open Equator.Rigid.Special.Radial.Forecast (Experiment)
open Thermal.Exclusion.Detection
open scoped Topology

structure Box (U : Ultrafilter ℕ) (a : ℕ → Spacing) where
  point : Point 2
  size : ℝ
  bound : ℝ
  center : ℕ → Site
  radius : ℕ → ℕ
  read : ℕ → Observable
  tracks : Tendsto (fun i => position (a i) (center i)) U (𝓝 point)
  scale : Tendsto (fun i => (a i).val * radius i) U (𝓝 size)
  steps : ∀ᶠ i in U, 2 ≤ radius i
  price : Mixing.Priced ↑U radius read bound

namespace Box

variable {U : Ultrafilter ℕ} {a : ℕ → Spacing} {n : ℕ} (X Y : Box U a)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R B A : ℝ} {m : Mesh ν F p Q R} {hν : IsFreeBoundaryState betaChi ν}

def placed (i : ℕ) : Observable :=
  fun σ => X.read i (QFTInfra.Lattice.MaximalCorrelation.translate (X.center i) σ)

theorem nonneg : 0 ≤ X.bound := by
  obtain ⟨i,hi⟩ := X.price.exists
  exact (prediction_nonneg _ _).trans hi.2.2

theorem bounded : ∀ᶠ i in U, IsBoundedObservable (X.placed i) := by
  filter_upwards [X.price] with i hi
  exact hi.1.translate _

def Apart (Z : Fin n → Box U a) : Prop :=
  Pairwise fun i j => 10*((Z i).size + (Z j).size) < dist (Z i).point (Z j).point

theorem apart {Z : Fin n → Box U a} (h : Apart Z) :
    ∀ᶠ k in U, ApartAt (fun i => (Z i).center k) (fun i => (Z i).radius k) := by
  have he : ∀ᶠ k in U, ∀ i j, i ≠ j →
      10*(((Z i).radius k : ℝ) + (Z j).radius k) < dist ((Z i).center k) ((Z j).center k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hi : i = j
    · exact .of_forall fun _ h => (h hi).elim
    have ht := (((Z i).scale.add (Z j).scale).const_mul 10).eventually_lt
      ((Z i).tracks.dist (Z j).tracks) (h hi)
    filter_upwards [ht] with k hk _
    apply (mul_lt_mul_iff_right₀ (a k).property).mp
    rw [mul_left_comm,mul_add]
    exact hk.trans_le (dist_position_le (a k) _ _)
  exact he.mono fun _ hk _ _ h => hk _ _ h

theorem fit (ha : Tendsto (fun k => (a k).val) U (𝓝 0)) {q : ℕ → ℕ}
    (hq : Tendsto (fun k => (a k).val * q k) U (𝓝 B)) (hs : ‖X.point‖ + 4*X.size < B) :
    ∀ᶠ k in U, StatisticalMechanics.move (X.center k) (box (4*X.radius k)) ⊆ box (q k-1) := by
  have h := (X.tracks.norm.add (X.scale.const_mul 4)).add ha
  rw [add_zero] at h
  filter_upwards [h.eventually_lt hq hs] with k hk
  rw [show ‖position (a k) (X.center k)‖ = (a k).val * ‖X.center k‖ from norm_sample_site _ _] at hk
  have he : ‖X.center k‖ + 4 * (X.radius k : ℝ) + 1 < q k :=
    (mul_lt_mul_iff_right₀ (a k).property).mp (lt_of_eq_of_lt (by ring) hk)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
  have hm := mem_box_norm.mp hy
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm
  have hr : 1 ≤ q k := by
    have : (0:ℝ) < q k := lt_of_le_of_lt (by positivity) he
    exact_mod_cast this
  apply mem_box_norm.mpr
  rw [Nat.cast_sub hr,Nat.cast_one]
  refine (norm_add_le (X.center k) y).trans ?_
  linarith only [hm,he]

variable {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def core (E : Experiment U P H) : Box U E.mesh.spacing where
  point := 0
  size := E.b
  bound := E.A
  center := fun _ => 0
  radius := E.r
  read := E.X
  tracks := tendsto_const_nhds.congr fun k => by funext i; simp [position]
  scale := by
    have h := E.setup.scale.mul E.ratio
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [E.planes.top.eventually_gt_atTop 0] with k hk
    rw [mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  steps := E.setup.radius.mono fun _ hk => hk.1
  price := E.setup.priced

theorem core_placed (E : Experiment U P H) : (core E).placed = E.X := by
  funext k σ
  exact congrArg (E.X k) (funext fun j => by change σ (0+j) = σ j; rw [zero_add])

open Collision (cell)

def probe (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F p Q R)
    (hU : (U : Filter ℕ) ≤ atTop) (v : Point 2) (hB : 0 < B)
    {T : Table} (hT : T ∈ Clean (ball 0 B)) (hp : Priced hν F p Q T B A)
    {ε : ℝ} (he : 0 < ε) : Box U m.spacing where
  point := v
  size := B
  bound := A+ε
  center k := cell (m.spacing k) v
  radius := (m.shift v B hB.le).radius
  read := (m.shift v B hB.le).read hν T
  tracks := (tracks_cell m.vanishing _ _ (Set.mem_univ v)).mono_left hU
  scale := (m.shift v B hB.le).scale.mono_left hU
  steps := ((tendsto_radius_steps m.vanishing hB (p := (m.shift v B hB.le).radius)
    (m.shift v B hB.le).scale).eventually_ge_atTop 2).filter_mono hU
  price := by
    let l := m.shift v B hB.le
    filter_upwards [(l.inside (hν := hν) hT).filter_mono hU,(hp l ε he).filter_mono hU] with k hk hk'
    exact ⟨sample_bounded _ _ _,hk,hk'⟩

theorem probe_placed (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F p Q R)
    (hU : (U : Filter ℕ) ≤ atTop) (v : Point 2) (hB : 0 < B)
    {T : Table} (hT : T ∈ Clean (ball 0 B)) (hp : Priced hν F p Q T B A)
    {ε : ℝ} (he : 0 < ε) :
    (probe hν m hU v hB hT hp he).placed = m.read hν (place v T) := by
  funext k
  exact (read_shift hν m v hB.le T k).symm

end Box

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote
end

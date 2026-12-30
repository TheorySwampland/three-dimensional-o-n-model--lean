module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Radii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Packing the central input and the displaced tables in a single enlarged
lattice box. The spacings and all point representatives stay fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Thermal.Exclusion.Delete.Exterior hiding position
open Planar.Stress.Fixed (IsBoundedObservable prediction tendsto_radius_steps)
open Planar.Stress.Fixed.Construction (boxWord)
open Planar.Stress.Fixed.Gap.Compact (ApartAt eventually_apartAt)
open Collision (cell)

/-- This box still leaves a gap before the exterior windows. -/
def enlarge (m : Mesh ν F p Q R) : Mesh ν F p Q (128*R) where
  spacing := m.spacing
  radius k := 128 * m.radius k
  site := m.site
  vanishing := m.vanishing
  law := m.law
  scale := (m.scale.const_mul 128).congr fun k => by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    ring
  tracks := m.tracks

theorem fit {a : ℕ → Spacing} {v : ℕ → Site} {q r : ℕ → ℕ} {x : Point 2} {B d : ℝ}
    (ha : Vanishing a) (hv : Tendsto (fun k => position (a k) (v k)) atTop (𝓝 x))
    (hq : Tendsto (fun k => (a k).val * (q k : ℝ)) atTop (𝓝 d))
    (hr : Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 B))
    (hs : ‖x‖ + 4*d < B) :
    ∀ᶠ k in atTop, StatisticalMechanics.move (v k) (box (4 * q k)) ⊆ box (r k - 1) := by
  have h := (hv.norm.add (hq.const_mul 4)).add (show Tendsto _ atTop _ from ha)
  rw [add_zero] at h
  filter_upwards [h.eventually_lt hr hs] with k hk
  rw [show ‖position (a k) (v k)‖ = (a k).val * ‖v k‖ from norm_sample_site _ _] at hk
  have he : ‖v k‖ + 4 * (q k : ℝ) + 1 < r k := by
    exact (mul_lt_mul_iff_right₀ (a k).property).mp (lt_of_eq_of_lt (by ring) hk)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
  have hm := mem_box_norm.mp hy
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm
  have hr' : 1 ≤ r k := by
    have : (0:ℝ) < r k := lt_of_le_of_lt (by positivity) he
    exact_mod_cast this
  apply mem_box_norm.mpr
  rw [Nat.cast_sub hr',Nat.cast_one]
  refine (norm_add_le (v k) y).trans ?_
  linarith only [hm,he]

theorem cons_separated {v : Fin n → Point 2} {d : Fin n → ℝ}
    (hv : ∀ i j, i ≠ j → 10*(d i + d j) < dist (v i) (v j))
    (hr : ∀ i, 10*(R + d i) < ‖v i‖) :
    Pairwise fun i j => 10*(Fin.cons (α := fun _ => ℝ) R d i + Fin.cons (α := fun _ => ℝ) R d j) <
      dist (Fin.cons (α := fun _ => Point 2) 0 v i) (Fin.cons (α := fun _ => Point 2) 0 v j) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => simpa only [Fin.cons_zero,Fin.cons_succ,dist_zero_left] using hr j
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero,Fin.cons_succ,dist_zero_right,add_comm] using hr i
    | succ j => exact hv i j fun he => hij (congrArg Fin.succ he)

/-- Simultaneously load the input and all small tables, in the order of
the list of marks. The bound at each wall is chosen strictly above its price. -/
theorem load_at (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hX : Input m X A)
    {H : ℝ} (outer : ℕ → ℕ) (hgr : Tendsto (fun k => (m.spacing k).val * (outer k : ℝ)) atTop (𝓝 H))
    (hH : 4*R < H) {v : Fin n → Point 2} {d P B : Fin n → ℝ} {Z : Fin n → Table}
    (ha : Apart R v d Z) (hi : ∀ j, ‖v j‖ + 4*d j < H)
    (hp : ∀ j, Priced hν F p Q (Z j) (d j) (P j)) (hb : ∀ j, P j < B j) :
    ∀ᶠ k in atTop, ∃ w : Motion.Front n (m.radius k) (X k),
      w.inside (outer k) ∧
      (∀ j, prediction (w.read j.succ) (w.radius j.succ) ≤ B j) ∧
      w.total = X k * m.read hν (∏ j, place (v j) (Z j)) k := by
  let μ (j : Fin n) := m.shift (v j) (d j) (ha.size j).le
  let c (k : ℕ) : Fin (n+1) → Site := Fin.cons 0 fun i => cell (m.spacing k) (v i)
  let q (k : ℕ) : Fin (n+1) → ℕ := Fin.cons (m.radius k) fun i => (μ i).radius k
  let Y (k : ℕ) : Fin (n+1) → Observable := Fin.cons (X k) fun i => (μ i).read hν (Z i) k
  let y : Config 2 (n+1) := Fin.cons 0 v
  let r : Fin (n+1) → ℝ := Fin.cons R d
  have hc : Tendsto (fun k => position (m.spacing k) ∘ c k) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    cases j using Fin.cases with
    | zero =>
      have hzero (b : Spacing) : position b 0 = 0 := by funext i; simp [position]
      simp only [Function.comp_apply,c,y,Fin.cons_zero,hzero]
      exact tendsto_const_nhds
    | succ j => exact tracks_cell m.vanishing _ _ (Set.mem_univ (v j))
  have hq (j) : Tendsto (fun k => (m.spacing k).val * (q k j : ℝ)) atTop (𝓝 (r j)) := by
    cases j using Fin.cases with
    | zero => exact m.scale
    | succ j => exact (μ j).scale
  have hr (j) : 0 < r j := by
    cases j using Fin.cases with
    | zero => exact hR
    | succ j => exact ha.size j
  have hs : ∀ᶠ k in atTop, ApartAt (c k) (q k) :=
    eventually_apartAt (a := m.spacing) (x := c) (y := y) (q := q) (r := r)
      (cons_separated ha.separate ha.far) hc hq
  have hf : ∀ᶠ k in atTop, ∀ j, StatisticalMechanics.move (c k j) (box (4*q k j)) ⊆
      box (outer k-1) := by
    refine eventually_all.mpr fun j => fit (v := fun k => c k j) (q := fun k => q k j)
      (r := outer) m.vanishing (tendsto_pi_nhds.mp hc j) (hq j) hgr ?_
    cases j using Fin.cases with
    | zero => simp only [y,r,Fin.cons_zero,norm_zero]; linarith only [hH]
    | succ j => exact hi j
  have hsteps : ∀ᶠ k in atTop, ∀ j, 2 ≤ q k j :=
    eventually_all.mpr fun j => (tendsto_radius_steps (p := fun k => q k j)
      m.vanishing (hr j) (hq j)).eventually_ge_atTop _
  filter_upwards [hs,hf,hsteps,hX.finite,hX.inside,
    eventually_all.mpr fun j => (μ j).inside (hν := hν) (ha.clean j),
    eventually_all.mpr fun j => hp j (μ j) _ (sub_pos.mpr (hb j))]
    with k hsep hfit hst hfin hins hloc hpr
  have hY (j) : IsBoundedObservable (Y k j) := by
    cases j using Fin.cases with
    | zero => exact hfin
    | succ j => exact sample_bounded _ _ _
  have hdep (j) : DependsOn (Y k j) (box (q k j) : Set Site) := by
    cases j using Fin.cases with
    | zero => exact hins
    | succ j => exact hloc j
  refine ⟨⟨c k,q k,Y k,rfl,rfl,rfl,hY,hdep,hst,hsep⟩,hfit,fun j => ?_,?_⟩
  · exact (hpr j).trans_eq (by ring)
  funext σ
  change boxWord (c k) (Y k) σ =
    X k σ * m.read hν (∏ j, place (v j) (Z j)) k σ
  have hg : m.read hν (∏ j, place (v j) (Z j)) k σ =
      ∏ j, m.read hν (place (v j) (Z j)) k σ := map_prod (MvPolynomial.eval _) _ _
  rw [hg,boxWord,Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ =>
    (congrFun (read_shift hν m (v i) (ha.size i).le (Z i) k) σ).symm)
  change X k _ = X k σ
  exact congrArg (X k) (funext fun y => by change σ (0+y) = σ y; rw [zero_add])

theorem load (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hX : Input m X A)
    {v : Fin n → Point 2} {d P B : Fin n → ℝ} {Z : Fin n → Table}
    (ha : Apart R v d Z) (hi : ∀ j, ‖v j‖ + 4*d j < 128*R)
    (hp : ∀ j, Priced hν F p Q (Z j) (d j) (P j)) (hb : ∀ j, P j < B j) :
    ∀ᶠ k in atTop, ∃ w : Motion.Front n (m.radius k) (X k),
      w.inside (128*m.radius k) ∧
      (∀ j, prediction (w.read j.succ) (w.radius j.succ) ≤ B j) ∧
      w.total = X k * m.read hν (∏ j, place (v j) (Z j)) k :=
  load_at hν hR hX (enlarge m).radius (enlarge m).scale (by linarith only [hR]) ha hi hp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end

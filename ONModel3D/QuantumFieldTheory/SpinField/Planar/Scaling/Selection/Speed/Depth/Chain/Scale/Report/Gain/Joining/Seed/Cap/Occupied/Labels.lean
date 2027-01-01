module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Foot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Build the occupied-site level on the same weights, components,
registration and centered products as the pressure layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure Spherical.Pressure.Space
open Spherical.Projection (Canvas)
open Real (exp)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ} {ι : V →L[ℝ] ↥(c.space ℂ G)}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Space.Vacuum g c a ι d N D} {p : Space.Vacuum.Parameters (g := g) N D R C L}
    {b : Space.Label v p s E P} {z : ↥(c.space ℂ G)} {u θ : ℝ} {j K : ℕ}

local notation "α" => Space.scalar c a z
local notation "β" => D*(5*R)

structure Contact {X Y : Type} (H : Gas X) (S : Finset (Finset X))
    {M : Gas Y} {T : Finset (Finset Y)} {F : Gas (Atom (Finset X))} {J : Type}
    (r : Fusion.Registration (blocks F) (Translation.Vacuum.next F (blocks H) S) M T J)
    (parent : X → Y) (K : ℕ) where
  Q : Gas X
  tracks : Tracks (blocks H) F
  extendsBase : ∀ x y, H.clash x y → Q.clash x y
  overlap : ∀ i ∈ atoms (blocks H) S, ∀ k ∈ atoms (blocks H) S, F.clash i k →
    ¬Q.Apart (region id i) (region id k)
  parents : Parents r parent Q (region id)
  lower : Reach Q (atoms (blocks H) S) (region id) K
  upper : Reach M r.domain r.site K

def level (b : Space.Label v p s E P) (t : Contact g.H g.S r s.parent K)
    (hu : 0 ≤ u) (hb : u ≤ 2*B) (ht : θ ∈ Set.Icc (0:ℝ) 1)
    (hz : ‖z‖ ≤ 5*R*θ) (hj : B*θ ≤ share j u) :
    Level g.G g.S (α) h.H h.S g.X J K j u where
  U := id
  N := N
  rank := (v.field p).rank
  d := d
  b := (β)*θ
  localGas := restricted v p ht.2 hz
  order := (v.field p).separate
  Q := t.Q
  F := F
  tracks := t.tracks
  overlap := t.overlap
  r := r
  up := s.parent
  parents := t.parents
  lower := t.lower
  upper := t.upper
  w := (fun i => s.R * b.w z i)
  l := s.l
  v := Registration.scaled (fun k => b.run k z) s.α s.l
  bound := allowance b hu hb ht hz hj
  sites x := (scaled b ht hz x).trans ((site_bound s ht.1 hj x).trans
    (mul_le_mul_of_nonneg_right (half_le_self hu) (pow_nonneg (by norm_num) _)))
  footprint := s.inside
  size := s.size
  nonneg k := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  split := r.allocation (fun i => mul_nonneg s.positive (b.nonnegative z i))
    (fun _ hk => b.bound z hk) s.allocate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! Use the two actual neighborhoods of the spherical pressure step,
including labels that collapse a short component onto one parent. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure.Geometry
open Spherical.Atlas (Cell)
variable {J : Type} {n b K : ℕ} {A : ℝ} {ha : 0 ≤ A} {hb : 0 < b}
    (q : Labels n b ha hb J) (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A)

def labels (q : Labels n b ha hb J) (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A)
    (hu : Uniform b A K) :
    Contact (contact (n*b) A ha) (active (n*b) A ha) (q.registration hn hb' hA)
      (Cell.parent hb) K where
  Q := Spherical.Pressure.Geometry.close n b A ha
  tracks := Labels.tracks_grid hn hb'
  extendsBase _ _ := proximity hn hb'
  overlap _ hi _ hk he := he (region_connected active_connected hi).1
    (region_connected active_connected hk).1
  parents := parents q hn hb' hA
  lower := by
    refine ⟨zone (A*b),?_,hu.2 (n*b) (Nat.mul_pos hn hb)⟩
    intro x y h _ _ _
    change dist x.center y.center ≤ A/(3*n) at h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [dist_comm,Nat.cast_mul]
    refine h.trans ?_
    field_simp
    linarith
  upper := ⟨zone A,fun _ _ h _ _ _ => mem_zone h,hu.1 n hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

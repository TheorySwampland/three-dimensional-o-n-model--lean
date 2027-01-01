module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.LocalOpening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Trailhead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For lists drawn from root witnesses, the sparse estimate only
needs the layout retaining the actual path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset MeasureTheory
open Raw (Weight Probe Panel Screen survey marginal)
open March (Band Zone)
open Frontier (Layout)
open Mesh (capacity)
open Real (exp)
open scoped Classical

variable {T U W : Type} [Fintype T] [DecidableEq U] [Fintype U]
    {R k m n w pivot last N : ℕ} {p α s b A₀ : ℝ}
    {M : Mesh T R k} {A : Archive U}
    {F : Folder M A p (ratio k (R^2) m)}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {P : Panel T W} {V : T → Probe Λ W} {μ ν : Weight Λ W}
    {C : T → Finset (Finset T)} {i : T}
    [MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W)]
    [IsProbabilityMeasure μ.law] [IsProbabilityMeasure ν.law]


open Shield.Zoom (onPath)

variable {X : Ports W} {z : Space} {j : Site} {use : T → Prop}

theorem trail_opening (c : Choice R k m α s b)
    (hu : 9*w ≤ 8*n) (hv : 512*span R k m ≤ n)
    (he : F.height 0 ≤ 2*n) (hside : ∀ i, M.side i ≤ 1)
    (hz : ∀ i, dist z (M.center i) ≤ (n:ℝ)+10*R)
    (h₀ : Frontier.Reserve (onPath M (plan F pivot last n) (span R k m)) μ.law ν.law (gain R s) A₀ N)
    (hd : Frontier.Deep (survey V (theta R) C) (onPath M (plan F pivot last n) (span R k m)) μ.law ν.law
      (exp (-(b*R))) (gain R s))
    (ha : Frontier.Sparse (survey V (theta R) C) (onPath M (plan F pivot last n) (span R k m)) μ.law ν.law
      (exp (-(b*R))) (gain R s))
    (hs : ∀ i, F.level i ≤ last → Frontier.Step (survey V (theta R) C)
      (onPath M (plan F pivot last n) (span R k m)) μ.law ν.law (exp (-(b*R))) (gain R s) (8/theta R) i)
    (ht : ∀ {A Y Z : Type} [Fintype A] (f : W → Y) (a : W → A) (g : Y → Z),
      X.Test (Trace.window w j) (Trace.window n j) f a g →
      ∀ x, Screen (outer M.balls use z n (span R k m)) (course F pivot last) n
        (w+2*span R k m) P V μ (.record f) (.record (g ∘ f)) x x (theta R) (a ∘ Prod.snd)) :
    Joining.Deep (marginal μ) X j w n (Projection.costAt (decay R k m) (coefficient α) n) := by
  obtain ⟨l,hl⟩ := wide_band (L := course F pivot last) M c.ranks use z
    (fun _ _ => Iff.rfl) (fun i _ => hside i) c.depth (u := (w:ℝ)) (by exact_mod_cast hu) hv
  have hr := zero_lt_one.trans_le c.big
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hreg := F.register pivot last (capacity R k (2*m)) (m := m) (le_max_left _ _)
  have hx := wide_horizon hn hr c.long he

  have h₁ : ∀ i, M.width i ≤ R := fun i =>
    mul_le_of_le_one_right (Nat.cast_nonneg _) (hside i)
  have h₂ : ∀ (I : Finset T), Frontier.Batch (course F pivot last) 0 I →
      wideLength n (span R k m)+1 ≤ I.card → Frontier.Batch (plan F pivot last n) 0 I := by
    intro I hb hh
    refine LocalList.batch ⟨?_,fun _ => ?_⟩ hb
    · intro i _ j _
      rw [ite_eq_left rfl]
      have hi := hz i
      rw [dist_comm] at hi
      linarith only [hi,hz j,h₁ i,h₁ j,hv,c.wide,Nat.cast_nonneg (α := ℝ) R,
        dist_triangle (M.center i) z (M.center j)]
    have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
    rw [Nat.cast_add,Nat.cast_one] at hh'
    have hu := (wide_rate hn hr).1.trans hh'
    rw [one_div,inv_mul_eq_div,div_le_iff₀' (by positivity)] at hu
    exact hu
  intro Y Y' Z _ f a g hf
  refine (Raw.actual (X := X) (z := j) (w := μ) (V := V) (P := P) (k := w) (j := n)
    (c.budget M) hl hn hreg hx ?_ ht f a g hf).trans
    (path_cost c.big c.positive.le c.path le_rfl (wide_rate hn hr).1)
  intro I hb hh hx
  obtain ⟨u,hu,hi⟩ := hx
  refine Frontier.sparse_hits h₀ hd (fun i => (V i).bounded_hit _) ha hs
    (Zoom.batch (h₂ I hb hh) fun _ => Zoom.trailhead hr ?_ hu hh hi)
  exact fun i => (h₁ i).trans c.wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end

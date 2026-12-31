module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Guarded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Inspection

/-! An outer estimate with uniform constants for graded masks,
terminal words and the wider annulus. The restart cutoff is not
used in either constant. -/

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

def decay (R k m : ℕ) := 1/(512*span R k m)

def coefficient (α : ℝ) := 6*grid.constant*α*exp 1

theorem Choice.long (c : Choice R k m α s b) : 1024 ≤ ratio k (R^2) m := by
  have hm := c.depth
  exact (show (1024:ℝ) ≤ 256^2 by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 256) (by omega : 2 ≤ 2*m+1)).trans
      (le_max_left _ _))

theorem Choice.decay_pos (c : Choice R k m α s b) : 0 < decay R k m :=
  one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le c.big))

theorem Choice.coefficient_pos (c : Choice R k m α s b) : 0 < coefficient α :=
  mul_pos (mul_pos (mul_pos (by norm_num) grid.positive) c.positive) (Real.exp_pos _)

abbrev course (F : Folder M A p (ratio k (R^2) m)) (pivot last : ℕ) :=
  F.layout pivot last (capacity R k (2*m))

variable {X : Ports W} {z : Space} {j : Site} {use : T → Prop}

theorem opening (c : Choice R k m α s b)
    (hu : 9*w ≤ 8*n) (hv : 512*span R k m ≤ n)
    (he : F.height 0 ≤ 2*n) (hside : ∀ i, use i → M.side i ≤ 1)
    (h₀ : Frontier.Reserve (course F pivot last) μ.law ν.law (gain R s) A₀ N)
    (hd : Frontier.Deep (survey V (theta R) C) (course F pivot last) μ.law ν.law
      (exp (-(b*R))) (gain R s))
    (ha : Frontier.Sparse (survey V (theta R) C) (course F pivot last) μ.law ν.law
      (exp (-(b*R))) (gain R s))
    (hs : ∀ i, F.level i ≤ last → Frontier.Step (survey V (theta R) C)
      (course F pivot last) μ.law ν.law (exp (-(b*R))) (gain R s) (8/theta R) i)
    (ht : ∀ {A Y Z : Type} [Fintype A] (f : W → Y) (a : W → A) (g : Y → Z),
      X.Test (Trace.window w j) (Trace.window n j) f a g →
      ∀ x, Screen (outer M.balls use z n (span R k m)) (course F pivot last) n
        (w+2*span R k m) P V μ (.record f) (.record (g ∘ f)) x x (theta R) (a ∘ Prod.snd)) :
    Joining.Deep (marginal μ) X j w n (Projection.costAt (decay R k m) (coefficient α) n) := by
  obtain ⟨l,hl⟩ := wide_band (L := course F pivot last) M c.ranks use z
    (fun _ _ => Iff.rfl) hside c.depth (u := (w:ℝ)) (by exact_mod_cast hu) hv
  have hr := zero_lt_one.trans_le c.big
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hreg := F.register pivot last (capacity R k (2*m)) (m := m) (le_max_left _ _)
  have hx := wide_horizon hn hr c.long he
  intro Y Y' Z _ f a g hf
  exact (Raw.deep (X := X) (z := j) (w := μ) (v := ν) (P := P) (k := w) (j := n)
    (c.budget M) hl hn hreg hx h₀ hd ha hs ht f a g hf).trans
    (path_cost c.big c.positive.le c.path le_rfl (wide_rate hn hr).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end

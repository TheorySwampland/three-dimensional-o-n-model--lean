module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Result
import Mathlib.Tactic.Positivity

/-! Local test maps and the induced price on a finite subpanel.
Only the cost of the full displaced cube is needed for errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset Reference UniqueCFT.Report Filter MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update (Layers posterior)
open Actual.Update.Ring (input input_two input_le span span_pos moment_iff Step start)
open Actual.Update.Dual (reading reading_apply Priced)
open Reverse (normAt normAt_nonneg normAt_mono lift mass)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m N n s l r a d k M : ℕ} {u v : Site}
    {H : Layers A} {δ D c C ρ B : ℝ} {ν : ProbabilityMeasure Ω}

def place (h : τ u (box n) ⊆ box s) : Reverse.Test A n →ₗ[ℝ] Reverse.Test A s where
  toFun f := f ∘ crop h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem place_apply (h : τ u (box n) ⊆ box s) (f : Reverse.Test A n) :
    place h f = f ∘ crop h := rfl

theorem place_lift (h : τ u (box n) ⊆ box s) (hn : M ≤ n) (f : Reverse.Test A M) :
    place h (lift hn f) = place ((map_subset_map.mpr (box_subset hn)).trans h) f := rfl

theorem lift_place (h : τ u (box n) ⊆ box s) (hs : s ≤ N) (f : Reverse.Test A n) :
    lift hs (place h f) = place (h.trans (box_subset hs)) f := rfl

theorem place_twice (h : τ u (box n) ⊆ box s) (h' : τ v (box s) ⊆ box N)
    (a : τ (v+u) (box n) ⊆ box N) (f : Reverse.Test A n) :
    place h' (place h f) = place a f := by
  funext x
  exact congrArg f (funext fun i => congrArg x (Subtype.ext (add_assoc v u i.val).symm))

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {F : Reverse.Row A N}

theorem norm_place (hq : ∀ S x, 0 < entries q S x) (hh : Homogeneous q)
    (hk : 0 < k) (h : τ u (box n) ⊆ box s) (f : Reverse.Test A n) :
    normAt q k (place h f) = normAt q k f := by
  refine le_antisymm ?_ ?_
  · exact (moment_iff hq hk _).mp (((table_crop hq hh h).moment _).mpr
      ((moment_iff hq hk f).mpr le_rfl))
  exact (moment_iff hq hk _).mp (((table_crop hq hh h).moment f).mp
    ((moment_iff hq hk (place h f)).mpr le_rfl))

theorem placed (hq : ∀ S x, 0 < entries q S x) (hh : Homogeneous q) (hk : 0 < k)
    (h : τ u (box n) ⊆ box s) (hs : s ≤ N) (hp : Priced q k a B F) :
    Priced q k 0 (B*(1+s)^a) (F.comp ((lift hs).comp (place h))) := by
  intro M hm f
  rw [LinearMap.comp_apply,LinearMap.comp_apply,place_lift,pow_zero,mul_one]
  have hu := hp s hs (place ((map_subset_map.mpr (box_subset hm)).trans h) f)
  rwa [norm_place hq hh hk ((map_subset_map.mpr (box_subset hm)).trans h) f] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end

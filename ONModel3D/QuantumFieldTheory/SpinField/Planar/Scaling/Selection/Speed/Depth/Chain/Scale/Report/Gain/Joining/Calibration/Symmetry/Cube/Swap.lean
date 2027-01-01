module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Read

/-! Replace any finite list of equivalent inputs. Neither the
layout nor the set of tested exterior words has to be changed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Function Finset
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k : ℕ}
    {h : Room F u η γ} {o : F.Tables} {x y z : Mass F u}

theorem Same.refl (x : Mass F u) : Same h o x x := fun _ _ => rfl

theorem Same.symm (hs : Same h o x y) : Same h o y x :=
  fun O hO => (hs O hO).symm

theorem Same.trans (hs : Same h o x y) (ht : Same h o y z) : Same h o x z :=
  fun O hO => (hs O hO).trans (ht O hO)

theorem Same.smul (hs : Same h o x y) (r : ℝ) : Same h o (r • x) (r • y) := by
  intro O hO
  rw [map_smul,map_smul,hs _ hO]

theorem same_sum {I : Type} [Fintype I] {a b : I → Mass F u} (hs : ∀ i, Same h o (a i) (b i)) :
    Same h o (∑ i, a i) (∑ i, b i) := by
  intro O hO
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => hs i _ hO

theorem same_product (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (L : Layout F u u k) {V W : Fin k → Mass F u} (hs : ∀ i, Same h o (V i) (W i)) :
    Same h o (L.product η h.fit.one h.upper V) (L.product η h.fit.one h.upper W) := by
  intro O hO
  have ha (S : Finset (Fin k)) : read h o L O (Gap.Release.swap S V W) = read h o L O V := by
    induction S using Finset.induction_on with
    | empty => rw [show Gap.Release.swap ∅ V W = V by funext i; simp [Gap.Release.swap]]
    | @insert i S h₀ ih =>
      have he : update (Gap.Release.swap S V W) i (V i) = Gap.Release.swap S V W := by
        have hv : Gap.Release.swap S V W i = V i := ite_eq_right h₀
        exact (congrArg (update (Gap.Release.swap S V W) i) hv.symm).trans (update_eq_self _ _)
      have ht : Gap.Release.swap (insert i S) V W = update (Gap.Release.swap S V W) i (W i) := by
        funext j
        by_cases e : j = i <;> simp [Gap.Release.swap,e]
      rw [ht,← single h o hO hi L i (hs i),he,ih]
  have hh := ha univ
  rw [show Gap.Release.swap univ V W = W by funext i; simp [Gap.Release.swap]] at hh
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Panel

/-! Assemble a direction-valued reading by summing its unnormalized word coefficients against the original test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open Marginal
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {k : ℕ}
    {f W : Ω → Direction} {F V : ℝ → Ω → Direction}

open Reference
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Actual.Update (Layers)
open Actual.Jet (Laws)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {N M s v i : ℕ} {U : Reference.Expansion ℕ A X} {x : X}
    {q₀ : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ}
    {hκ : 0 < κ} {hq₀ : ∀ s i, Lower (q₀ s i) κ} {G : Laws A X S}
    {hM : M ≤ S v} {γ : ℝ → X}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem panel_sum (hκ : 0 < κ) (hq₀ : ∀ s i, Lower (q₀ s i) κ) (G : Laws A X S)
    (v : ℕ) (x : X) (i : ℕ) (hM : M ≤ S v) (g : Word A M → Direction) :
    (∑ y : Word A M, Advance.panel_read hκ hq₀ G v x i hM
      (fun z => C ((Pi.single y 1 : Word A M → ℝ) z)) * g y) =
    Advance.panel_read hκ hq₀ G v x i hM g := by
  simp only [Advance.panel_read,Advance.weighted,Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior.crop,
    Function.comp_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single_of_mem (extract hM z) (mem_univ _),Pi.single_eq_same,map_one,mul_one]
  intro y _ hy
  rw [Pi.single_eq_of_ne (Ne.symm hy),map_zero,mul_zero,zero_mul]

theorem original (hq : ∀ S y, 0 < entries q S y)
    (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X) (g : Word A M → Direction) :
    Ancestor.reading (table q hq (box M)) (relative q U s x (box M)) g =
      ∑ y, PowerSeries.mk (fun d => U (box M) y s d (fun _ => x)) * g y := by
  refine sum_congr rfl fun y _ => ?_
  have he : C (entries q (box M) y) * relative q U s x (box M) y =
      PowerSeries.mk (fun d => U (box M) y s d (fun _ => x)) := by
    ext d
    rw [coeff_C_mul,relative_coeff,coeff_mk,mul_div_cancel₀ _ (hq _ _).ne']
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * g y) he)

theorem panel_link (hq : ∀ S y, 0 < entries q S y)
    (hs : ∀ y : Word A M, Grade.linked k
      (PowerSeries.mk fun d => U (box M) y s d (fun _ => x),
        fun t => Advance.panel_read hκ hq₀ G v (γ t) i hM (fun z => C ((Pi.single y 1 : Word A M → ℝ) z))))
    {g : Word A M → Direction} {g' : ℝ → Word A M → Direction}
    (hg : ∀ y, Grade.linked k (g y,fun t => g' t y)) :
    Grade.linked k (Ancestor.reading (table q hq (box M)) (relative q U s x (box M)) g,
      fun t => Advance.panel_read hκ hq₀ G v (γ t) i hM (g' t)) := by
  rw [original]
  simp_rw [← panel_sum hκ hq₀ G v _ i hM (g' _)]
  exact total (fun y => (hs y).mul (hg y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end

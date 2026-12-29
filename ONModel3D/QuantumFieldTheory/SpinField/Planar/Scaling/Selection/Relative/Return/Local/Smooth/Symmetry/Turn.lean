module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low

/-! The lattice symmetries act on formal tests and commute with the posterior.
They fix every centered neutral insertion, and with it every neutral label in
the stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Low (Outer Inner)
open Letter.Period (seriesPartial)
open MeasureTheory (lpNorm)

variable {T e : ℝ}

/-- One lattice symmetry on formal tests. -/
def turn (v : Model Q Δ m A) (r : ℕ) (g : Group3) :
    Module.End (MvPowerSeries (Fin r) ℝ) (Series (Fin r) (regular v.fixed)) :=
  linear (v.U.onTest v.fixed g)

variable (g : Group3)

theorem turn_posterior (x : Test) : turn v r g (posterior s x) = posterior s (turn v r g x) := by
  apply Series.ext
  intro d
  rw [turn,term_linear,posterior,lift_term,lift_term,map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [v.U.onTest_posterior v.estimates (s.dynamics.posterior s.dynamics.potential s.dynamics.initial)
    s.dynamics.invariant,term_linear]

theorem turn_shift (u : Site) (x : Test) :
    turn v r g (linear (S u) x) = linear (S (v.U.site g u)) (turn v r g x) := by
  apply Series.ext
  intro d
  simp only [turn,term_linear]
  exact v.U.onTest_shift v.fixed v.homogeneous g u _

theorem turn_blend (x y : Test) : turn v r g (blend x y) = blend (turn v r g x) (turn v r g y) := by
  apply Series.ext
  intro d
  simp only [turn,term_linear,LocalTest.blend_term,map_sum]
  exact sum_congr rfl fun c _ => v.U.onTest_times v.fixed g _ _

theorem turn_partial (i : Fin r) (x : Test) :
    seriesPartial i (turn v r g x) = turn v r g (seriesPartial i x) := by
  apply Series.ext
  intro d
  simp only [turn,seriesPartial,term_linear,term_ofFn,map_smul]

theorem turn_amount (k p : ℕ) (x : Test) : amount v M k p (turn v r g x) = amount v M k p x := by
  refine sum_congr rfl fun d _ => tsum_congr fun j => ?_
  rw [turn,term_linear]
  change _ * lpNorm _ _ _ = _ * lpNorm _ _ _
  rw [v.U.onTest_apply,v.U.operator_slice,v.U.operator_lp]

theorem turn_centered (w : Letter.Period.Neutral s) (i : Fin r) :
    turn v r g (w.centered i) = w.centered i := by
  let y : Test := linear (v.U.I v.fixed) (w.column i)
  have hy : turn v r g y = y := by
    apply Series.ext
    intro d
    simp only [turn,y,term_linear]
    exact v.U.invariant v.fixed g _
  have h₀ : turn v r g (embed (Meet.Restart.Layer.unitTest v.estimates)) =
      embed (Meet.Restart.Layer.unitTest v.estimates) := by
    rw [turn,linear_embed]
    exact congrArg embed (v.U.onTest_unit v.estimates g)
  have hc : w.centered i = y-reading s.dynamics.Q y • embed (Meet.Restart.Layer.unitTest v.estimates) := rfl
  rw [hc,map_sub,map_smul,hy,h₀]

theorem turn_insertion (w : Letter.Period.Neutral s) (n : ℕ) (j : Fin r) :
    turn v r g (insertionInput w n j) = insertionInput w n j := by
  simp only [insertionInput,normalizedInsertion,map_sum,map_smul,turn_centered]

/-- The matrix of a symmetry in one layer. -/
def turnMatrix (V : Spectrum s T) (e : ℝ) (i j : Band.EnergyIndex v T e) : B :=
  V.entry a M i (turn v r g ((V.layer e).column j))

theorem turn_entry (V : Spectrum s T) (he : e ≤ T) (i : Band.EnergyIndex v T e) (x : Test) :
    V.entry a M i (turn v r g x) = ∑ j, turnMatrix a M g V e i j * V.entry a M j x := by
  refine (V.dual e).factor (a.eval M) (a.eval_tail M) V.cutoff he V.outside V.inside
    (fun i => ((V.dual e).row i).comp (turn v r g)) (V.layer e).increment (V.layer e).zero ?_ i x
  intro i x
  have h : turn v r g (rescale s e x) = rescale s e (turn v r g x) := by
    rw [rescale,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,turn_posterior]
  rw [LinearMap.comp_apply,h,(V.dual e).motion]
  simp only [map_add,map_sum,map_mul]
  rfl

variable {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)

theorem neutral_entry (h : Available s) (V : Spectrum s T) (i : Band.EnergyIndex v T 3) (j : Fin r) :
    V.entry a M i ((neutral p w j).input 0) = V.entry a M i (w.centered j) := by
  obtain ⟨γ,h₃,_,ha⟩ := tail_above a M p w h
  have hs := (insertion_split a M p w (V.inside.low V.cutoff) 0 j).scalar ((V.dual 3).row i)
  have h₀ (x : Fin r → Test) : normalizedInsertion w x 0 j = x j := by
    rw [normalizedInsertion,sum_eq_single_of_mem j (mem_univ j)]
    · rw [insertionScale,pow_zero,pow_zero,Matrix.one_apply_eq,map_one,mul_one,one_smul]
    · intro l _ hl
      rw [insertionScale,pow_zero,pow_zero,Matrix.one_apply_ne hl,mul_zero]
      exact zero_smul R (x l)
  rw [insertionInput,remainderInput,h₀,h₀,map_add,map_add] at hs
  have hz : a.eval M ((V.dual 3).row i (insertionTail p w j)) = 0 := ha V j 3 h₃ i
  rw [hz,add_zero] at hs
  exact hs.symm

/-- The symmetries fix every neutral label in the stationary quotient. -/
theorem turn_neutral (h : Available s) (n : ℕ) (j : Fin r) :
    Product.Agrees a M (turn v r g ((neutral p w j).input n)) ((neutral p w j).input n) := by
  let P := neutral p w j
  let x (n : ℕ) := turn v r g (P.input n)-P.input n
  have hx (n : ℕ) : posterior s (x (n+1)) = x n := by
    have h₁ : posterior s (P.input (n+1)) = P.input n := P.frame.normalized_step n _
    simp only [x,map_sub,← turn_posterior,h₁]
  have hg (k p : ℕ) (hp : 2 ≤ p) : ∃ C ≥ (0:ℝ), ∀ n, amount v M k p (x n) ≤ C*(b^P.growth)^n := by
    obtain ⟨C,hC,h₁⟩ := input_growth M P k hp
    refine ⟨2*C,by positivity,fun n => (Product.amount_sub v M k hp _ _).trans ?_⟩
    rw [turn_amount,mul_assoc,two_mul]
    exact add_le_add (h₁ n) (h₁ n)
  have hz {T : ℝ} (V : Spectrum s T) (e : ℝ) (i : Band.EnergyIndex v T e) (n : ℕ) :
      V.entry a M i (x n) = 0 := by
    have heT : e ≤ T := (Band.level_range (Band.level_mem i)).2
    have hs (n : ℕ) (i : Band.EnergyIndex v T e) : V.entry a M i (x n) =
        V.entry a M i (turn v r g (P.input n))-V.entry a M i (P.input n) := by
      simp only [x,Band.Spectrum.entry,map_sub]
    by_cases hd : e = 3
    · subst hd
      refine entry_pull_power a M V n (fun i => ?_) i
      have h₁ (l : ℕ) : ((posterior s)^l) (x l) = x 0 := by
        induction l with
        | zero => rfl
        | succ l ih => rw [pow_succ,mul_apply_eq_comp,hx,ih]
      rw [h₁,hs,turn_entry a M g V heT]
      simp only [P,neutral_entry a M p w h V]
      rw [← turn_entry a M g V heT,turn_centered,sub_self]
    · rw [hs,turn_entry a M g V heT]
      have h₂ (i : Band.EnergyIndex v T e) : V.entry a M i (P.input n) = 0 :=
        entry_distinct a M V P hd i n
      simp only [h₂,mul_zero,sum_const_zero,sub_zero]
  intro J
  have hf := pure_zero a M h hx hg hz n J
  rw [map_zero,map_zero] at hf
  rw [← sub_eq_zero,← map_sub,← map_sub]
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end

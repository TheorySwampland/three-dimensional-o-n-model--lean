module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Discard

/-! At order zero, each ordinary column may be replaced by one fixed
finite table. The cutoff is chosen above the total scaling weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest average)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Module MvPowerSeries Finset Filter MeasureTheory
open LocalTest (regular blend)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)
local notation "τ" => residue a.drift M a.experiment.zero

/-- Transfer a limit by changing one argument at a time. -/
theorem replace_limit {ι E : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → E) → ℕ → ℝ) (u v : ι → E)
    {l : ℝ} (hu : Tendsto (F u) atTop (𝓝 l))
    (h : ∀ (s : Finset ι) (i : ι), i ∉ s →
      Tendsto (fun n => F (s.piecewise v u) n - F ((insert i s).piecewise v u) n)
        atTop (𝓝 0)) :
    Tendsto (F v) atTop (𝓝 l) := by
  have aux (s : Finset ι) : Tendsto (F (s.piecewise v u)) atTop (𝓝 l) := by
    induction s using Finset.induction_on with
    | empty => simpa only [piecewise_empty] using hu
    | @insert i s hi ih =>
      have ht := ih.sub (h s i hi)
      rw [sub_zero] at ht
      exact ht.congr fun n => sub_sub_cancel _ _
  simpa only [piecewise_univ] using aux univ

variable {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)

theorem cylinder_limit (h : Smooth.Available s) (V : Band.Spectrum s T)
    (hT : ((3*q:ℕ):ℝ) < T) (I : Fin q → Fin r) (u : ∀ i, CubicTest v T (s.vector (I i)))
    {x : Fin q → Site} (hx : Function.Injective x) :
    Tendsto (fun n => (b^n)^(3*q) * letterIntegral v (fun i => (u i).letter)
      (fun i => (width m)^n • x i)) atTop (𝓝 (neutralKernel a M p w I (siteRow x))) := by
  let U (i) := p.ordinary w (I i)
  let W (i) := (u i).letter
  let X (n : ℕ) (i : Fin q) : Site := (width m)^n • x i
  let F (f : Fin q → regular v.fixed) (n : ℕ) := (b^n)^(3*q) * letterIntegral v f (X n)
  refine replace_limit F U W (ordinary_limit a M p w h I hx) fun J i hi => ?_
  let f := J.piecewise W U
  let g := (insert i J).piecewise W U
  have hfg (j) (hj : j ≠ i) : f j = g j := (piecewise_insert_of_ne J W U hj).symm
  have hi₀ : Band.readings v T (Function.update f i (f i-g i) i) = 0 := by
    rw [Function.update_self,map_sub,show f i = U i from piecewise_eq_of_notMem _ _ _ hi,
      show g i = W i from piecewise_insert_self ..]
    exact sub_eq_zero.mpr (CubicTest.readings_eq p w V (I i) (u i)).symm
  refine (discard_high a M h V hT (Function.update f i (f i-g i)) hx i hi₀).congr fun n => ?_
  change _ = (b^n)^(3*q) * letterIntegral v f (X n) - (b^n)^(3*q) * letterIntegral v g (X n)
  rw [← mul_sub,letter_sub f (X n) s g i hfg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Iterate
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary

/-! The field dilation at the flattened width is exactly the nested
dilation. The law at that terminal depth is the simultaneous private
readout of the fine translated letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference Meet MeasureTheory Filter Stress Critical QFTInfra.Foundation
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extent grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {a Δ : ℝ}

theorem rule_push {r : ℕ} {J : Channel (width r) A} (hi : Mixing.Interior J)
    (p : Site → Law A) (i : Site) :
    Tree.push (Terminal.rule hi) p i =
      (Law.array fun d : ↥J.cell => p (width r • i + d.val)).bind J.rule :=
  Sensor.restrict (fun d => p (Tree.child r i d)) (Terminal.cell hi)
    (fun _ _ he => Subtype.ext (congrArg (fun d : ↥(box r) => d.val) he)) J.rule

theorem push_power (hc : Mixing.Interior K) (t : ℕ) (p : Site → Law A) :
    Tree.push (Tree.power (Terminal.rule hc) t) p =
      (Tree.push (Terminal.rule hc))^[t+1] p := by
  let Y : Recovery.Letter.Sensor A 0 0 := ⟨fun _ => p,fun _ _ => measurable_const,
    fun _ _ _ _ _ => rfl⟩
  exact Tree.iterate_read (Terminal.rule hc) Y StatisticalMechanics.PhaseDiagram.XY.aligned t

theorem D_combine (Δ : ℝ) (m r : ℕ) (ω : Field 2) :
    Sensor.D Δ r (Sensor.D Δ m ω) = Sensor.D Δ (combine m r) ω := by
  have he (f : SpinTest 2) : Dilation.pull (Recovery.Letter.Restart.wide m)
      (Dilation.pull (Recovery.Letter.Restart.wide r) f) =
        Dilation.pull (Recovery.Letter.Restart.wide (combine m r)) f := by
    apply SchwartzMap.ext
    intro x
    change f ((width r:ℝ) • ((width m:ℝ) • x)) =
      f ((width (combine m r):ℝ) • x)
    rw [Tree.width_combine,Nat.cast_mul,mul_smul]
  apply ContinuousLinearMap.ext
  intro f
  change ((width r:ℝ)^3 / (width r:ℝ)^Δ) •
    (((width m:ℝ)^3 / (width m:ℝ)^Δ) • ω
      (Dilation.pull (Recovery.Letter.Restart.wide m) (Dilation.pull
        (Recovery.Letter.Restart.wide r) f))) = _
  rw [he,smul_smul,div_mul_div_comm,← mul_pow,
    ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),← Nat.cast_mul,← Tree.width_combine]
  rfl


variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {W : Reader A} {q : Letters A}

theorem push_fixed (hc : Mixing.Interior K) (hμ : ConformalLaw μ Δ)
    (hw : Realizes μ Δ K q W a) (t : ℕ) :
    ∀ᵐ ω ∂μ.toMeasure, W.sensor.read ω =
      (Tree.push (Terminal.rule hc))^[t+1] (W.sensor.read (Sensor.D Δ (extent m t) ω)) := by
  have h := hw.translated hμ
  induction t with
  | zero =>
    filter_upwards [h] with ω hω
    rw [Tree.extent,Function.iterate_one,push hc]
    exact funext hω
  | succ t ih =>
    filter_upwards [h,(Sensor.preserving hμ m).quasiMeasurePreserving.ae ih] with ω hω hω'
    rw [Tree.extent,← D_combine,Function.iterate_succ_apply',← hω',push hc]
    exact funext hω

theorem realization (hc : Mixing.Interior K) (hμ : ConformalLaw μ Δ)
    (hw : Realizes μ Δ K q W a) {t : ℕ}
    {J : Channel (width (extent m t)) A} (hi : Mixing.Interior J)
    (hm : Margin J a) (he : Terminal.rule hi = Tree.power (Terminal.rule hc) t) :
    Realizes μ Δ J q W a := by
  refine ⟨hw.room,hw.narrow,hm,hw.inside,hw.positive,?_,hw.draw⟩
  filter_upwards [push_fixed hc hμ hw t] with ω hω
  rw [← push_power hc,← he,push hi] at hω
  rw [← origin W ω,← origin (Sensor.step Δ J W) ω]
  exact congrFun hω 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end

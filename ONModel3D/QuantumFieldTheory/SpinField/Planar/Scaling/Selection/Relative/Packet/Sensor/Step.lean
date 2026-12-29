module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Tile

/-! One coarse cell reads private letters from the dilated field
before applying its finite transition rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor

open Critical Reference MeasureTheory UniqueCFT.Report QFTInfra.Foundation Stress
open Recovery.Letter.Restart (wide tile)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ}

def D (Δ : ℝ) (m : ℕ) (ω : Field 2) : Field 2 :=
  ((width m:ℝ)^3 / (width m:ℝ)^Δ) • (ω.comp (Dilation.pull (wide m)))

theorem measurable (Δ : ℝ) (m : ℕ) : Measurable (D Δ m) :=
  (continuous_const_smul _).measurable.comp ((Dilation.pull (wide m)).precomp ℝ).continuous.measurable

def step (Δ : ℝ) (K : Channel (width m) A) (U : Reader A) : Reader A where
  law ω := (Law.array (fun i : ↥K.cell => U.sensor.read (D Δ m ω) i.val)).bind K.rule
  measurable a := by
    refine Finset.measurable_sum _ fun x _ => Measurable.mul ?_ measurable_const
    exact Finset.measurable_prod _ fun i _ =>
      (U.sensor.measurable i.val (x i)).comp (measurable Δ m)

theorem placed (Δ : ℝ) (m : ℕ) (d : ↥(box m)) (f : RealTest) (j : Fin 2) (ω : Field 2) :
    ((D Δ m ω).comp (Reference.translate d.val)) (componentTest j f) =
      ω (componentTest j (tile Δ m d f)) := by
  rw [Recovery.Letter.Restart.placed,map_smul]
  rfl

theorem commute (Δ : ℝ) (m : ℕ) (ω : Field 2) (i : Site) :
    D Δ m (ω.comp (Reference.translate i)) =
      (D Δ m ω).comp (Reference.translate (width m • i)) := by
  apply ContinuousLinearMap.ext
  intro f
  suffices h : Reference.translate i (Dilation.pull (wide m) f) =
      Dilation.pull (wide m) (Reference.translate (width m • i) f) from
    congrArg (fun g => ((width m:ℝ)^3 / (width m:ℝ)^Δ) • ω g) h
  apply SchwartzMap.ext
  intro x
  change f ((width m:ℝ) • (x - fun j => (i j:ℝ))) =
    f ((width m:ℝ) • x - fun j => ((width m • i) j:ℝ))
  rw [smul_sub]
  congr 2
  funext j
  simp

theorem step_read (Δ : ℝ) (K : Channel (width m) A) (U : Reader A) (ω : Field 2) (i : Site) :
    (step Δ K U).sensor.read ω i =
      (Law.array (fun j : ↥K.cell => U.sensor.read (D Δ m ω) (width m • i + j.val))).bind K.rule := by
  simp only [step,Reader.sensor,commute,translate_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor
end

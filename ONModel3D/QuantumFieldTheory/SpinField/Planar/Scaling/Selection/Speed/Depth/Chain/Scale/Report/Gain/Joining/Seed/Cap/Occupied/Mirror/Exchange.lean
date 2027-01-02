module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Law

/-! Both record maps have the original common law. Transfer the full polynomial moment bound and interchange the arguments of their joint observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference
open Reference.Reflection (FinitePositive)
open Recovery.Layer.Match
open Equator.Rigid (normalizedLaw)
open Selection.Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Recovery.Letter.Restart (wide)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {m N R K : ℕ} {v i : Site}
    {f g : (Probe → ℝ) → ℝ}

open Letter.Period.Magnetic.Initial (Moments)
variable (hP : Sphere.Positive Q Δ) (hΔ : Stress.ConformalLaw Q Δ)
local notation "μ₀" => normalizedLaw Q
local notation "a" => record Δ m R v N
local notation "b" => other Δ m R v N
local notation "ν₀" => Measure.map (Reference.Reflection.read direct) (ProbabilityMeasure.toMeasure (normalizedLaw Q))

def pair (μ : FieldLaw 2) (Δ : ℝ) (m R : ℕ) (v : Site) (N : ℕ) (f g : (Probe → ℝ) → ℝ) :=
  ∫ ω, f (record Δ m R v N ω) * g (other Δ m R v N ω) ∂μ.toMeasure

include hΔ in
theorem mapped (m R : ℕ) (v : Site) (N : ℕ) :
    MeasurePreserving (other Δ m R v N) (μ₀).toMeasure (ν₀) :=
  (show MeasurePreserving (Reference.Reflection.read direct) (μ₀).toMeasure (ν₀) from
    ⟨Reference.Reflection.measurable_read _,rfl⟩).comp (preserving hΔ _ _ _ _)

include hΔ in
theorem unroll (m R : ℕ) (v : Site) (N : ℕ) (hf : Measurable f) (hg : Measurable g) :
    pair (μ₀) Δ m R v N f g = cross (μ₀) direct (reflectedAt Δ) f g := by
  have hm := preserving hΔ m R v N
  have ht := (hf.comp (Reference.Reflection.measurable_read (reflectedAt Δ))).mul (hg.comp (Reference.Reflection.measurable_read direct))
  exact (integral_map hm.measurable.aemeasurable ht.aestronglyMeasurable).symm.trans
    (congrArg (fun ν => ∫ ω, f (Reference.Reflection.read (reflectedAt Δ) ω) * g (Reference.Reflection.read direct ω) ∂ν) hm.map_eq)

include hP hΔ

theorem recorded (m R : ℕ) (v : Site) (N : ℕ) :
    MeasurePreserving (record Δ m R v N) (μ₀).toMeasure (ν₀) :=
  (show MeasurePreserving (Reference.Reflection.read (reflectedAt Δ)) (μ₀).toMeasure (ν₀) from
    ⟨Reference.Reflection.measurable_read _,(radial_positive hP hΔ).marginal.symm⟩).comp (preserving hΔ _ _ _ _)

theorem square (hf : Measurable f) (hs : MemLp (f ∘ (a)) 2 (μ₀).toMeasure) :
    MemLp f 2 (ν₀) := by
  have ht := recorded hP hΔ m R v N
  rw [← ht.map_eq,memLp_map_measure_iff hf.aestronglyMeasurable ht.measurable.aemeasurable]
  exact hs

theorem turn (hf : Measurable f) (hg : Measurable g)
    (hs : MemLp (f ∘ (a)) 2 (μ₀).toMeasure)
    (ht : MemLp (g ∘ (a)) 2 (μ₀).toMeasure) :
    pair (μ₀) Δ m R v N f g = pair (μ₀) Δ m R v N g f := by
  rw [unroll hΔ _ _ _ _ hf hg,unroll hΔ _ _ _ _ hg hf]
  exact switch (radial_positive hP hΔ) hf hg (square hP hΔ hf hs) (square hP hΔ hg ht)

theorem moments (hf : Measurable f) (hs : Letter.Period.Magnetic.Initial.Moments (μ₀) (f ∘ (a))) :
    Letter.Period.Magnetic.Initial.Moments (μ₀) (f ∘ (b)) := by
  intro n
  exact (square hP hΔ (f := fun x => f x ^ n) (hf.pow_const _) (hs n)).comp_measurePreserving
    (mapped hΔ m R v N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end

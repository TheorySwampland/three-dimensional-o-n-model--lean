module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Patch

/-! A joint amplitude entry first predicts two labels on the full
exterior and then averages their overlap on the two retained records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Filter Recovery.Separation.Transfer
open Recovery.Plane (ProjectionTransport)

section Reading

variable {Ω : Type*} (D J : MeasurableSpace Ω) [MeasurableSpace Ω]

def reading (ν : Measure Ω) (f g : Ω → ℝ) :=
  ν[overlap (ν[f | D]) (ν[g | D]) | J]

theorem mem_reading {ν : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    : MemLp (reading D J ν f g) 2 ν :=
  (mem_overlap (hf.condExp one_le_two) (hg.condExp one_le_two)).condExp one_le_two

theorem measurable_reading (ν : Measure Ω) (f g : Ω → ℝ) :
    Measurable[J] (reading D J ν f g) :=
  stronglyMeasurable_condExp.measurable

end Reading

variable {Ξ E Ω : Type*} {J K : MeasurableSpace E}
    [MeasurableSpace Ξ] [MeasurableSpace E] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} {μ : Measure E}
    {π : ℕ → Ξ → Ω} {G : Ξ → E}
    {D R : ℕ → MeasurableSpace Ω}
    {X Y : E → ℝ} {P Q : ℕ → Ω → ℝ}

theorem transport (hd : ProjectionTransport ρ ν μ π G D J)
    (hr : ProjectionTransport ρ ν μ π G R K)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hP : ∀ n, MemLp (P n) 2 ν) (hQ : ∀ n, MemLp (Q n) 2 ν)
    (hx : Square ρ (fun n => P n ∘ π n) (X ∘ G))
    (hy : Square ρ (fun n => Q n ∘ π n) (Y ∘ G)) :
    Square ρ (fun n => reading (D n) (R n) ν (P n) (Q n) ∘ π n) (reading J K μ X Y ∘ G) :=
  hr.project (mem_overlap (hX.condExp one_le_two) (hY.condExp one_le_two))
    (fun n => mem_overlap ((hP n).condExp one_le_two) ((hQ n).condExp one_le_two))
    (square_overlap (hd.project hX hP hx) (hd.project hY hQ hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end

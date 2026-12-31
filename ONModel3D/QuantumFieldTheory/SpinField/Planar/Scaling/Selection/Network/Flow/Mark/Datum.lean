module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart

/-! A raw diagram coordinate is an affine reading of the table at fixed width, even if the diagram is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Slot

variable {ι κ J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} (o : F.Tables) (η : Wide) {x : (ι → ℝ) → Table.Map F.Tone}

def datum (x : (ι → ℝ) → Table.Map F.Tone) (w : Family) (z : ι → ℝ) : ℝ :=
  value F.cost F.period_pos (F.put o η.width (x z)) η.width w

theorem datum_analytic (hx : AnalyticAt ℝ x 0) (w : Family) :
    AnalyticAt ℝ (datum o η x w) 0 := by
  let K := load F.ratio.val F.cost η.val w
  let s : Site F.ratio.val F.cost K Unit :=
    { width := fun _ => η.width
      family := fun _ => w
      factor := fun _ => 1
      width_measurable := measurable_const
      family_measurable := measurable_const
      factor_measurable := measurable_const
      nonneg := (load_pos F.ratio.property F.cost_pos _ _).le
      positive := fun _ => η.nonneg
      pays := fun _ => by rw [abs_one,one_mul]; exact le_rfl }
  let f := s.read (A := F.protect) F.ratio.property F.cost_pos F.period_pos
  have he : datum o η x w = (Table.eval ()) ∘ f ∘ F.put o η.width ∘ x := by
    funext z
    change _ = s.read _ _ _ _ ()
    rw [Site.read_apply,show s.factor () = 1 from rfl,one_mul]
    rfl
  rw [he]
  exact ((Table.eval ()).analyticAt _).comp ((s.read_analytic _ _ _ _).comp
    ((put_analytic o η (x 0)).comp hx))

def Trace.diagram (t : Trace ι J) (o : F.Tables) (η : Wide)
    (x : (ι → ℝ) → Table.Map F.Tone) (w : Family) := t.take (datum o η x w)

theorem Trace.weighted_diagram (t : Trace ι J) (hx : AnalyticAt ℝ x 0)
    {A : Type} [Fintype A] (c : A → ℝ) (w : A → Family) :
    t.take (fun z => ∑ i, c i * datum o η x (w i) z) =
      ∑ i, algebraMap ℝ J (c i) * t.diagram o η x (w i) :=
  t.weighted c (fun i => datum_analytic o η hx (w i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end

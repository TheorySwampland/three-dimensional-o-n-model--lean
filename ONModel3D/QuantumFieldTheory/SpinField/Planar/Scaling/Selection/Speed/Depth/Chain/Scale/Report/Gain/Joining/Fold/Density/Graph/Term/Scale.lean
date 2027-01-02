module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Address
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Arithmetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Near

/-! Read a scalar and its mask simultaneously on every selected open diagram. Only the active set must satisfy the next admissibility test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}

open Real (exp)


open Network.Flow (Hulled Tuning)
open Time (extent)
variable {ι : Type} [MeasurableSpace ι]
    {V V' : Hulled → Prop} {g : Hulled → Hulled} {m : Hulled → ℝ}
    {M C : ℝ}

variable {A H : Table.Map F.Tone → Address ι → ℝ}
    {T U : Sample X (Address ι)}

theorem Mobile.constant (h : Mobile l w v q (budget ι F V) A T)
    (hw : PositiveScale l w) (c : ℝ) :
    Mobile l w v q (budget ι F V) (fun z b => c * A z b)
      (fun s n x b => PowerSeries.C c * T s n x b) :=
  h.pull hw (admissible_weight (m := fun _ => c) ι F measurable_const (abs_nonneg _)
    (fun _ => le_rfl) (fun _ _ h₀ => h₀))

theorem Mobile.weight (h : Mobile l w v q (budget ι F V) A T)
    (hw : PositiveScale l w)
    (hm : Measurable m) (hM : 0 ≤ M) (hb : ∀ p, |m p| ≤ M)
    (hv : ∀ p, m p ≠ 0 → V' p → V p) :
    Mobile l w v q (budget ι F V') (fun z b => m (graph b) * A z b)
      (fun s n x b => PowerSeries.C (m (graph b)) * T s n x b) :=
  h.pull hw (admissible_weight ι F hm hM hb hv)

theorem Mobile.map (h : Mobile l w v q (budget ι F V) A T)
    (hw : PositiveScale l w) (hg : Measurable g)
    (hm : Measurable m) (hM : 0 ≤ M) (hb : ∀ p, |m p| ≤ M)
    (hc : ∀ p, m p ≠ 0 → extent F (g p) ≤ C + extent F p)
    (hv : ∀ p, m p ≠ 0 → V' p → V (g p)) :
    Mobile l w v q (budget ι F V') (fun z b => m (graph b) * A z (assign g b))
      (fun s n x b => PowerSeries.C (m (graph b)) * T s n x (assign g b)) :=
  h.pull hw (admissible_assign ι hg hm hM hb hc hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end

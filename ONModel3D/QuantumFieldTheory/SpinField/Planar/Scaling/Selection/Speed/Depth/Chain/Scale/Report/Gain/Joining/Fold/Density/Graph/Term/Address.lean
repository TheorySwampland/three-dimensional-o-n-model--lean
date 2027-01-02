module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Template
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every branch keeps the absolute time, the relative period, and the original color. Opening one wall changes only the diagram and its admissibility test. -/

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

abbrev Address (ι : Type) := ℤ × ℤ × Hulled × ι

def budget (ι : Type) [MeasurableSpace ι] (F : Frame κ) (V : Hulled → Prop) :
    Budget (Address ι) where
  cost b := |(b.1:ℝ)| + extent F b.2.2.1
  measurable := ((measurable_of_countable (fun a : ℤ => |(a:ℝ)|)).comp measurable_fst).add
    ((Time.measurable_extent F).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  span b := |(b.1:ℝ)| + extent F b.2.2.1 + |(b.2.1:ℝ)|
  valid b := V b.2.2.1

def graph (b : Address ι) := b.2.2.1

theorem measurable_graph (ι : Type) [MeasurableSpace ι] :
    Measurable (graph (ι := ι)) := measurable_fst.comp (measurable_snd.comp measurable_snd)

def assign (g : Hulled → Hulled) (b : Address ι) : Address ι :=
  (b.1,b.2.1,g (graph b),b.2.2.2)

theorem measurable_assign (hg : Measurable g) : Measurable (assign (ι := ι) g) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((hg.comp (measurable_graph ι)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))

theorem budget_fee (ι : Type) [MeasurableSpace ι] (F : Frame κ) (V : Hulled → Prop)
    (ε : ℝ) (a j : ℤ) (p : Hulled) (i : ι) :
    (budget ι F V).fee ε (a,j,p,i) = exp (-ε)^a.natAbs * exp (-(ε * extent F p)) := by
  rw [fee_int,← Real.exp_add]
  change exp (-(ε * (|(a:ℝ)| + extent F p))) = _
  ring_nf

theorem admissible_assign (ι : Type) [MeasurableSpace ι]
    (hg : Measurable g) (hm : Measurable m) (hM : 0 ≤ M) (hb : ∀ p, |m p| ≤ M)
    (hc : ∀ p, m p ≠ 0 → extent F (g p) ≤ C + extent F p)
    (hv : ∀ p, m p ≠ 0 → V' p → V (g p)) :
    Admissible (budget ι F V) (budget ι F V') (assign g) (m ∘ graph) := by
  refine ⟨measurable_assign hg,hm.comp (measurable_graph ι),⟨M,hM,fun b => hb (graph b)⟩,
    ⟨C,1,one_pos,?_⟩,⟨C,1,zero_le_one,?_⟩,fun b => hv (graph b)⟩
  · rintro ⟨a,j,p,i⟩ hp
    change |(a:ℝ)| + extent F (g p) ≤ C + 1 * (|(a:ℝ)| + extent F p)
    linarith only [hc p hp]
  rintro ⟨a,j,p,i⟩ hp _
  change |(a:ℝ)| + extent F (g p) + |(j:ℝ)| ≤ C + 1 * (|(a:ℝ)| + extent F p + |(j:ℝ)|)
  linarith only [hc p hp]

theorem admissible_weight (ι : Type) [MeasurableSpace ι] (F : Frame κ)
    (hm : Measurable m) (hM : 0 ≤ M) (hb : ∀ p, |m p| ≤ M)
    (hv : ∀ p, m p ≠ 0 → V' p → V p) :
    Admissible (budget ι F V) (budget ι F V') id (m ∘ graph) :=
  admissible_assign (C := 0) ι measurable_id hm hM hb
    (fun _ _ => (zero_add _).symm.le) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Line
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Separated
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Offset

/-! The displacement and cancellation used by each retained label, with the same gain on every allowed signed probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet

open Finset

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Mirror.Insert (Rule Probe)
open Source (Within Steep Cancels moved gain)

variable {ι α : Type} {R : Rule ι α}

structure Motion (R : Rule ι α) where
  shift : ι → α → Site
  radius : ι → ℕ
  order : ι → ℕ
  gap : ι → ℕ
  mass : ι → ℝ
  kernel : ι → (α → ℝ) → Site → ℝ
  cancellation : ∀ i q, R.allows i q → Cancels (radius i) (order i) (mass i) (kernel i q)
  apply : ∀ (N : ℕ+) i q (F : SpinConfiguration N → ℝ) σ,
    moved (radius i) (kernel i q) F σ =
      ∑ x ∈ R.nodes i, q x * F (Cumulant.Model.move (shift i x) σ)
  rate : ∀ i, R.gain i = mass i * (gain * radius i / gap i)^order i

variable {d K : ℕ} {b : ℝ} {a : ℤ → ℝ}

def coarse (h : Shift K b a) (hd : d ≤ K) (w g : ι → ℕ) :
    Motion (Insert.coarseRule h hd w g) where
  shift i m := axis (8 * w i * m)
  radius i := 8 * w i * K
  order _ := d
  gap := g
  mass _ := b * Insert.mass K d
  kernel i q := coarseWeight K (w i) q
  cancellation i _ hq := Insert.Line.cancels hq (w i)
  apply _ i _ F σ := moved_coarse (w i) F σ
  rate _ := rfl

variable {o : ι → Site} {c : ι → ℕ} {H : ι → Site → Site → ℝ}

def fineRule (h : ∀ i, High (o i) (c i) d b (H i)) (y : ι → Site) (g : ι → ℕ) :
    Rule ι Site where
  nodes i := Table.Smooth.box (c i)
  weight i z := H i (y i) (y i + z)
  allows i := Cancels (c i) d (1+b)
  gain i := (1+b) * (gain * c i / g i)^d
  fee _ := 1
  own i := (h i).cancels _
  nonneg i := by
    have := (h i).toLocal.nonneg
    unfold gain
    positivity
  one _ := le_rfl

def fine (h : ∀ i, High (o i) (c i) d b (H i)) (y : ι → Site) (g : ι → ℕ) :
    Motion (fineRule h y g) where
  shift _ z := z
  radius := c
  order _ := d
  gap := g
  mass _ := 1+b
  kernel _ q := q
  cancellation _ _ hq := hq
  apply _ _ _ _ σ := Source.moved_apply σ
  rate _ := rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet
end

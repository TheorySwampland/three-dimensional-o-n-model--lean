module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Same

/-! A frozen report consists exactly of a public label and the
array of child reports selected by that label. The change of names
depends only on the subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band.Tree (combine child child_mem grouped)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {q r g n : ℕ} {H : Type} [MeasurableSpace H]
    (P : Plan H (volume : Measure (Heights q))) (ν : ProbabilityMeasure Ω)
    (c : Site) (L : ℕ) (hr : r = width g * n) (m : ℝ)

def chunk (w : Site → H) : Sensor (Digits P.m (Row q n)) c L :=
  code P.size (window ν c L hr m (level P ∘ w))

def source (a : H) : Sensor (Word (Digits P.m (Row q n)) g) c (combine g L) :=
  grouped (chunk P ν c L hr m fun _ => a) g

theorem chunk_child (w : Site → H) (σ : Ω) (i : Site) (b : ↥(box g)) :
    (chunk P ν c L hr m w).read σ (child g i b) =
      (chunk P ν c L hr m (fun _ => w i)).read σ (child g i b) := by
  change symbol P.size (value ν c L hr m (level P ∘ w) (child g i b) σ) =
    symbol P.size (value ν c L hr m (level P ∘ fun _ => w i) (child g i b) σ)
  refine congrArg (symbol P.size) (funext fun k => ?_)
  simp only [value,part_child,Function.comp_apply]

theorem chosen_source (w : Site → H) (σ : Ω) (i : Site) :
    (chosen (source P ν c L hr m) w).read σ i = (grouped (chunk P ν c L hr m w) g).read σ i := by
  change (Law.array fun b => (chunk P ν c L hr m (fun _ => w i)).read σ (child g i b)) =
    Law.array fun b => (chunk P ν c L hr m w).read σ (child g i b)
  exact congrArg Law.array (funext fun b => (chunk_child P ν c L hr m w σ i b).symm)

theorem same_chosen (w : Site → H) :
    Same (chosen (source P ν c L hr m) w) (grouped (chunk P ν c L hr m w) g) :=
  fun i => Matching.of_equiv (Equiv.refl _) fun σ x =>
    congrArg (fun p => p.mass x) (chosen_source P ν c L hr m w σ i)

variable [Fintype H] [MeasurableSingletonClass H]

def rename : (H × Word (Digits P.m (Row q n)) g) ≃ P.Alphabet (Row q r × Fin 2) :=
  (Equiv.refl H).prodCongr (flatten (divide q hr) P.m)

theorem source_mass (hν : IsFreeBoundaryState betaChi ν)
    (σ : Ω) (i : Site) (w : H × Word (Digits P.m (Row q n)) g) :
    ((labelled (label P) (source P ν c L hr m)).read σ i).mass w =
      ((frozen P ν c (combine g L) r m).read σ i).mass (rename P hr w) := by
  rw [frozen_mass]
  exact congrArg ((label P).mass w.1 * ·)
    (flatten_mass (divide q hr) P.size
      (Draw.projection ν c (combine g L) q r m i σ (level P w.1))
      (fun b => value ν c L hr m (fun _ => level P w.1) (child g i b) σ)
      (value_child hν c L hr m (fun _ => level P w.1) i σ) w.2)

theorem same_frozen (hν : IsFreeBoundaryState betaChi ν) :
    Same (labelled (label P) (source P ν c L hr m)) (frozen P ν c (combine g L) r m) :=
  fun i => Matching.of_equiv (rename P hr) fun σ => source_mass P ν c L hr m hν σ i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Proxy

/-! Transfer the estimates for the frozen rows to the full
parent grid. Each child table is tested in its own units. Only
after regrouping is the public height label averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Piece (Heights Row Vector)
open Recovery.Letter.Quantize (Plan)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {q r g n L : ℕ} {c : Site} {H A : Type} [MeasurableSpace H] [Fintype H]
    [MeasurableSingletonClass H] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m ε : ℝ}
    {P : Plan H (volume : Measure (Heights q))}

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 500000 in
theorem lift_frozen (hν : IsFreeBoundaryState betaChi ν) (R : Regroup ε) (hg : R.start ≤ g)
    (hr : r = width g * n) (S : Set Site) (p : Law (P.Alphabet (Row q r × Fin 2))) (T : Sensor A c L)
    (h : ∀ w : Site → H, ∃ a : Law (Digits P.m (Row q n)),
      Everywhere ((masked (chunk P ν c L hr m w) a (children g S)).pair T) R.δ) :
    Everywhere ((masked (frozen P ν c (combine g L) r m) p S).pair (grouped T g)) ε := by
  let X := source P ν c L hr m
  let b : Law (Word (Digits P.m (Row q n)) g) :=
    Law.array fun _ => symbol P.size (0 : Vector q n)
  let Y := fun u => masked (X u) b S
  let Z := grouped T g
  let p₀ := (labelled (label P) X).read (Stress.Fixed.exterior 0) 0
  have hs := (same_labelled_mask (label P) X S b p₀).trans
    ((same_frozen P ν c L hr m hν).mask p₀ p S)
  refine ((same_labelled_pair (label P) Y Z).trans (hs.pair (Same.refl Z))).everywhere
    (labelled_everywhere _ _ fun w => ?_)
  obtain ⟨a,ha⟩ := h w
  have h₁ := (same_chosen_mask X w S b).trans ((same_chosen P ν c L hr m w).mask b b S)
  have h₂ := (same_mask_group (g := g) (chunk P ν c L hr m w) a b S).trans h₁.symm
  exact ((same_pair_group (masked (chunk P ν c L hr m w) a (children g S)) T g).trans
    ((h₂.pair (Same.refl Z)).trans (same_chosen_pair Y Z w).symm)).everywhere (R.result g hg ha)

theorem lift_grid (hν : IsFreeBoundaryState betaChi ν) (t : Tolerance ε) (R : Regroup (ε/2))
    (hg : R.start ≤ g) (hr : r = width g * n) (hp : Frozen P ν r m t.δ)
    (S : Set Site) (p : Law (P.Alphabet (Row q r × Fin 2))) (T : Sensor A c L)
    (h : ∀ w : Site → H, ∃ a : Law (Digits P.m (Row q n)),
      Everywhere ((masked (chunk P ν c L hr m w) a (children g S)).pair T) R.δ) :
    Everywhere ((masked (Draw.grid P ν c (combine g L) r m) p S).pair (grouped T g)) ε := by
  refine t.left (masked_close t.positive.le (fun _ v _ i hi => ?_) p S)
    (lift_frozen hν R hg hr S p T h)
  exact hp (Recovery.Layer.Match.Draw.reference c _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end

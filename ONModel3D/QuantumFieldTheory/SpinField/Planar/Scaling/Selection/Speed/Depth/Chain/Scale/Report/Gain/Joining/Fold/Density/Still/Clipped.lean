module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Crop.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Clip

/-! Clip the product as a single function of the full exterior report. No cutoff is applied to individual legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Critical Reference
open Meet.Reading (project)
open Meet.Erase (inputs)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] {m j k g N : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {U : Set Site}
    {B r ε δ : ℝ}
variable [NormedAddCommGroup X]
    {T : Profile.Panel A} {G : T.Test → X → Direction}
    {x : X} {E : Finset T.I} {n : ℕ} {H M : ℝ}

def charge (B ε : ℝ) (j n : ℕ) := exp (ε*j)*B^n

theorem charge_nonneg (hB : 1 ≤ B) (ε : ℝ) (j n : ℕ) : 0 ≤ charge B ε j n :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans hB) _)

def values (T : Profile.Panel A) (G : T.Test → X → Direction) (x : X)
    (E : Finset T.I) (o : T.Ω) := ∏ i ∈ E, T.leg G o i x

def clipped (T : Profile.Panel A) (G : T.Test → X → Direction) (x : X)
    (E : Finset T.I) (B ε : ℝ) (k j : ℕ) (o : T.Ω) :=
  Crop.cut B ε k j E.card (values T G x E o)

omit [Fintype A] in
theorem clipped_le (hB : 1 ≤ B) (hr : 0 ≤ r) (hu : r ≤ 1)
    (T : Profile.Panel A) (G : T.Test → X → Direction) (x : X)
    (E : Finset T.I) (ε : ℝ) (k j : ℕ) (o : T.Ω) :
    testNorm k r (clipped T G x E B ε k j o) ≤ charge B ε j E.card :=
  (TreeJet.norm_scale hr hu k _).trans (Crop.cut_bound hB ε k j _ _)

theorem guard (h : Survey.sites K Y w ⊆ S)
    (hl : ∀ i : Survey.Index w, (↑(inputs K (Y (w.get i)).2 (Y (w.get i)).1) : Set Site) ⊆ Uᶜ)
    (hB : 1 ≤ B) (hr : 0 ≤ r) (hu : r ≤ 1)
    (mark : Fin 2 → A → ℝ)
    (g : (Survey.panel K Y mark w).Test → X → Direction) (x : X)
    (E : Finset (Survey.Index w)) (ε : ℝ) (k j : ℕ) :
    TreeJet.Guard k r Uᶜ (report (channel h)
      (clipped (Survey.panel K Y mark w) g x E B ε k j)) (charge B ε j E.card) :=
  (located h hl).guard _ (charge_nonneg hB ε j E.card) (clipped_le hB hr hu _ g x E ε k j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end

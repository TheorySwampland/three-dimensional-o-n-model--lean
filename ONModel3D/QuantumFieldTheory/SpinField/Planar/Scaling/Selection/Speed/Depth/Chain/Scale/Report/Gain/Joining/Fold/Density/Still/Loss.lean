module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Clipped

/-! Recover the unclipped product against any second observation on the same record with a square-moment bound. -/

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

omit [Fintype A] in
theorem loss {q : T.Test → ℝ} {g : T.Ω → Direction}
    (hB : 1 ≤ B) (hε : 0 < ε) (hq : ∀ o ∈ T.atoms, 0 ≤ q (T.joint o))
    (hm : ∑ o ∈ T.atoms, q (T.joint o) *
      testNorm k 1 (values T G x E o)^(2+Crop.extra M ε 2) ≤
        (exp (ε/2*j)*B^E.card)^(2+Crop.extra M ε 2))
    (hH : 0 ≤ H) (hg : ∑ o ∈ T.atoms, q (T.joint o) * testNorm k 1 (g o)^2 ≤ H^2) :
    testNorm k 1 ((∑ o ∈ T.atoms, C (q (T.joint o)) * (g o * values T G x E o)) -
        ∑ o ∈ T.atoms, C (q (T.joint o)) * (g o * clipped T G x E B ε k j o)) ≤
      H * charge B (-M) j E.card :=
  Crop.pair hB hε hq M hm hH hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end

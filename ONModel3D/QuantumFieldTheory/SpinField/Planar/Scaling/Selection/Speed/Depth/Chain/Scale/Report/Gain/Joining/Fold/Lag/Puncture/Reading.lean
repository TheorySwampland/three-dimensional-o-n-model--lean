module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Deposit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Stem

/-! Keep the two directed relative offsets of a physical mark distinct. Both axis terms use the original measurable pair at its own sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Filter Finset Reference PowerSeries WordJet Fold.Density
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Profile.Panel A)
    [Fintype A] (U : ℤ → Expansion ℕ A X) (s j : ℕ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

local notation "G" => Profile.test U s (-(j:ℤ)) (S := T.sites)

def magnetic (c : Site) :=
  raw T G x (hole U s j V x y c)

def reference (c : Site) (i : T.I) :=
  axis T G x (hole U s j V x y c) i

def near (z : Site) (d : ℕ) (i : T.I) (v : Site) :=
  magnetic T U s j V x y (z+v) -
    C (1/2:ℝ) * T.series G x * (reference T U s j V x y v i +
      reference T U s j V x y (Survey.axis d+v) i)

theorem reading (c : Site) :
    sheet T U s j V x y c =
      magnetic T U s j V x y c -
        C (1/2:ℝ) * T.series G x * ∑ i ∈ T.legs, reference T U s j V x y c i :=
  split T G x (hole U s j V x y c)

theorem read_sum (S : Finset Site) :
    ∑ c ∈ S, sheet T U s j V x y c =
      (∑ c ∈ S, magnetic T U s j V x y c) -
        C (1/2:ℝ)*T.series G x * ∑ i ∈ T.legs, ∑ c ∈ S, reference T U s j V x y c i := by
  simp only [reading,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (s := S) (t := T.legs)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end

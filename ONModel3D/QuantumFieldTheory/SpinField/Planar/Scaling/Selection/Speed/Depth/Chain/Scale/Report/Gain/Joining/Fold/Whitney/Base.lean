module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Derive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Sensed

/-! Uniform re-expansion at the next visit. Both sides of a comparison use one layer, one cutoff, and a common test direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000

open Critical Filter Asymptotics Finset Meet Reference Network
open Selection.Path Selection.Path.Series
open WordJet PowerSeries
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {U : ℤ → Reference.Expansion ℕ A X}
    {κ : Type} {F : Flow.Frame κ}
    {p : ℕ → ℕ → F.Tone → X → Direction}

def Cylinders (l : Filter ℕ) (w : ℕ → ℝ) (d : ℕ → X)
    (U : ℤ → Reference.Expansion ℕ A X) :=
  ∀ B q M : ℕ, ∀ K > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ᶠ s in l, ∀ i : ℤ,
    (i.natAbs:ℝ) ≤ B*Meet.window w s →
    ∀ S ⊆ box ((Meet.depth w B s)^q), ∀ f : (↥S → A) → ℝ, (∀ z, |f z| ≤ 1) →
    ∀ y, ‖y‖ ≤ K*w s →
      |(∑ j ∈ range (m+1), PowerSeries.coeff j (Profile.test U s i f (d s+y))) -
       (∑ j ∈ range (m+1), PowerSeries.coeff j (Profile.test U (s+1) i f y))| ≤ w s^M

def Sparse (l : Filter ℕ) (w : ℕ → ℝ) (d : ℕ → X)
    {b : ℕ} (K : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width b) A)
    (U : ℤ → Reference.Expansion ℕ A X) :=
  ∀ B q M : ℕ, ∀ C > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ᶠ s in l, ∀ i : ℤ,
    (i.natAbs:ℝ) ≤ B*Meet.window w s →
    ∀ S ⊆ box ⌈Real.exp (B*Meet.window w s)⌉₊,
    ∀ {I : Type} [Fintype I] (P : (↥S → A) → I → ℝ),
    ∀ n ≤ Meet.depth w B s, Survey.Sensed K ((Meet.depth w B s)^q) n P →
    ∀ g : I → ℝ, (∀ z, |g z| ≤ 1) → ∀ y, ‖y‖ ≤ C*w s →
      let f := fun t => ∑ z, P t z * g z
      |(∑ j ∈ range (m+1), PowerSeries.coeff j (Profile.test U s i f (d s+y))) -
       (∑ j ∈ range (m+1), PowerSeries.coeff j (Profile.test U (s+1) i f y))| ≤ w s^M

def Graphs (l : Filter ℕ) (w : ℕ → ℝ) (d : ℕ → X)
    (F : Flow.Frame κ) (p : ℕ → ℕ → F.Tone → X → Direction) :=
  ∀ B M : ℕ, ∀ᶠ D in atTop, ∀ K > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ᶠ s in l,
    ∀ t, F.size t ≤ B*Meet.window w s → ∀ y, ‖y‖ ≤ K*w s →
      |(∑ j ∈ range (m+1), PowerSeries.coeff j (p s (Meet.depth w D s) t (d s+y))) -
       (∑ j ∈ range (m+1), PowerSeries.coeff j (p (s+1) (Meet.depth w D s) t y))| ≤ w s^M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Sum

/-! Integrate each recorded word over its main region and subtract the axial response at each original occurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Filter MeasureTheory Finset WordJet PowerSeries Reference
open QFTInfra.Foundation (Point)
open Network.Flow.Mark (Book)
open Lag.Puncture
open Survey (Index)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {t : F.Tone} {u : Contact.Words t} {b : Book κ}
    {m j s k n : ℕ} {δ R W G L r H ε : ℝ}
    {K : Channel m A} {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {x y : X}
    {V : X → X → (↥(box (j^2)) → A) → Direction}

local notation "p₁" => Contact.marks b t j u
local notation "a₀" => Subtype.val (Signal.step F j)
local notation "T₁" => Survey.panel K Y mark p₁
local notation "A₀" => C (1/2:ℝ) * Profile.Panel.series T₁ (Profile.test U s (-(j:ℤ))) x

def aggregate (b : Book κ) (u : Contact.Words t) (δ R : ℝ)
    (a : Direction) (g : Point 2 → Direction)
    (h : Fin u.toList.length → Point 2 → Direction) : Direction :=
  integrate (Tile.main b u δ R) g -
    a * ∑ i, integrate (Tile.side (Tile.scale b u i) δ R) (h i)

def Collection (K : Channel m A) (Y : Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
    (b : Book κ) (u : Contact.Words t) (δ R G L W r : ℝ) (k n : ℕ)
    (g : Point 2 → Direction) (h : Fin u.toList.length → Point 2 → Direction) : Prop :=
  let p := Contact.marks b t j u
  let T := Survey.panel K Y mark p
  Sampled F G L W r j k n (Tile.origin t) (Tile.main b u δ R)
    (Belt.main p δ (F.period^j*R)) (Lag.Puncture.magnetic T U s j V x y) g ∧
  ∀ i : Index p, Sampled F G L W r j k n 0
    (Tile.side (Tile.scale b u (Target.numbering b j u i)) δ R)
    (Belt.side (p.get i).2.1 δ (F.period^j*R))
    (fun v => Lag.Puncture.reference T U s j V x y v i) (h (Target.numbering b j u i))

variable {g : Point 2 → Direction} {h : Fin u.toList.length → Point 2 → Direction}

theorem Collection.relax {N : ℕ} (hs : Collection K Y mark U s j V x y b u δ R G L W r k n g h)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hN : N ≤ n) :
    Collection K Y mark U s j V x y b u δ R G L W r k N g h :=
  ⟨hs.1.relax hr hN,fun i => (hs.2 i).relax hr hN⟩

theorem Collection.approximate (hr : r ∈ Set.Icc (0:ℝ) 1) (hW : 1 ≤ W)
    (hf : Collection K Y mark U s j V x y b u δ R G L W r k n g h)
    (hm : Tile.Fits a₀ (Tile.origin t) (Belt.main p₁ δ (F.period^j*R))
      (Tile.main b u δ R) (r^n) (exp (widthPrice F G L * W)) ε)
    (hs : ∀ i : Index p₁, Tile.Fits a₀ 0
      (Belt.side ((p₁).get i).2.1 δ (F.period^j*R))
      (Tile.side (Tile.scale b u (Target.numbering b j u i)) δ R)
      (r^n) (exp (widthPrice F G L * W)) ε)
    (ha : testNorm k 1 A₀ ≤ H) :
    let E := ((k:ℝ)+1)*ε
    testNorm k 1 (Belt.retained K Y mark U s j V x y p₁ δ (F.period^j*R) -
      aggregate b u δ R A₀ g h) ≤ E + H*((p₁).length*E) := by
  intro E
  obtain ⟨h₁,h₂⟩ := hf
  unfold aggregate
  rw [← Equiv.sum_comp (Target.numbering b j u)
    (fun i => integrate (Tile.side (Tile.scale b u i) δ R) (h i))]
  exact combine (p := p₁) (δ := δ) (R := F.period^j*R) ha (h₁.compare hr hW hm)
    (fun i => (h₂ i).compare hr hW (hs i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end

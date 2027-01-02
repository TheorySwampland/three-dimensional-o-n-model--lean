module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Collection

/-! Return each signed axial integral to its original word index and retain coefficientwise integrability on all windows. -/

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

def mainValue (K : Channel m A) (Y : Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
    (b : Book κ) (u : Contact.Words t) : Point 2 → Direction :=
  let p := Contact.marks b t j u
  let T := Survey.panel K Y mark p
  measuredCell F j (Tile.origin t) (Lag.Puncture.magnetic T U s j V x y)

def axisValue (K : Channel m A) (Y : Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
    (b : Book κ) (u : Contact.Words t) (i : Fin u.toList.length) : Point 2 → Direction :=
  let p := Contact.marks b t j u
  let T := Survey.panel K Y mark p
  measuredCell F j 0 (fun v => Lag.Puncture.reference T U s j V x y v
    ((Target.numbering b j u).symm i))

local notation "M₁" => mainValue K Y mark U s j V x y b u
local notation "S₁" => axisValue K Y mark U s j V x y b u
local notation "α₁" => Tile.origin t
local notation "i₁" => Target.numbering b j u
local notation "R₁" => F.period^j*R

theorem axisValue_at (i : Index p₁) :
    S₁ (i₁ i) = measuredCell F j 0
      (fun v => Lag.Puncture.reference T₁ U s j V x y v i) := by
  simp only [axisValue,Equiv.symm_apply_apply]

variable {B : ℝ}

theorem collected (hr : 0 ≤ r)
    (h₀ : ∀ z ∈ Tile.main b u δ R ∪ Tile.tiles a₀ α₁ (Belt.main p₁ δ R₁),
      let c := Tile.address a₀ α₁ z
      a₀*‖c‖ ≤ B ∧ Capped F G L W (r^(n+2)) j k (Lag.Puncture.magnetic T₁ U s j V x y c))
    (h₁ : ∀ i : Index p₁, ∀ z ∈ Tile.side (Tile.scale b u (i₁ i)) δ R ∪
      Tile.tiles a₀ 0 (Belt.side (List.get p₁ i).2.1 δ R₁),
      let c := Tile.address a₀ 0 z
      a₀*‖c‖ ≤ B ∧ Capped F G L W (r^(n+2)) j k (Lag.Puncture.reference T₁ U s j V x y c i)) :
    Collection K Y mark U s j V x y b u δ R G L W r k n M₁ S₁ := by
  refine ⟨sampled hr (fun z hz => (h₀ z (Or.inl hz)).1) (fun z hz => (h₀ z hz).2),?_⟩
  intro i
  rw [axisValue_at]
  exact sampled hr (fun z hz => (h₁ i z (Or.inl hz)).1) (fun z hz => (h₁ i z hz).2)

theorem Collection.integrable {f : Point 2 → Direction}
    {g : Fin u.toList.length → Point 2 → Direction}
    (h : Collection K Y mark U s j V x y b u δ R G L W r k n f g) :
    (∀ q ≤ k, IntegrableOn (fun z => coeff q (f z)) (Tile.main b u δ R)) ∧
      ∀ i, ∀ q ≤ k, IntegrableOn (fun z => coeff q (g i z)) (Tile.side (Tile.scale b u i) δ R) := by
  refine ⟨h.1.1,fun i => ?_⟩
  obtain ⟨a,rfl⟩ := (Target.numbering b j u).surjective i
  exact (h.2 a).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end

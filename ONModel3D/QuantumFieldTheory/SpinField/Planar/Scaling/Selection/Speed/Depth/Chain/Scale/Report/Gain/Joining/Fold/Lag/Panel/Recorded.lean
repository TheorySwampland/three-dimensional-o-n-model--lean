module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Step

/-! Identify the signed row at the center with the actual coefficient experiment. One cutoff works for every test on every available finite box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    (mark : Fin 2 → A → ℝ) (u : List Signal.Mark)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

open Actual.Ancestor Meet
open Meet.Reading (project)
open Potential.Posterior (crop)

local notation "H" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "U₀" => fun t => localWords (Meet.Reading.Sample.law ((Q₀) t)) (H t)

def recorded (t j : ℕ) : I → X → Direction :=
  localRow d mark u ((Q₀) t).law (H t) t j

def reference (p : Potential.Profile v g w Z D hκ r f S χ)
    (mark : Fin 2 → A → ℝ) (u : List Signal.Mark) (t : ℕ) (x : X) : Direction :=
  Lag.normalize mark (localWords (Test.sample (Z t) (positive (p.hz t) hκ)).law
    (measured_rows (Jet.row p.R p.F) t)) 0 0 u x

theorem shows (p : Potential.Profile v g w Z D hκ r f S χ) (k : ℕ) :
    ∀ᶠ t in g, Displays (measured_rows (Jet.row p.R p.F) t) (Jet.row p.R p.F t) k := by
  have h₀ : ∀ᶠ t in g, p.q t (p.R t) = (fun t (_ : ℤ) => Z t) t 0 := by
    filter_upwards [p.geometry.positions] with t ht
    exact congrArg Z ht
  have h₁ := p.series.priced (z := fun t (_ : ℤ) => Z t) h₀
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr
    (fun i _ => h₁.unit i)] with t ht i hi x
  exact Ray.diagonal (directions X) (Jet.row p.R p.F t)
    (ht i (Finset.mem_range.mpr hi)) (p.series.graded t i) x

theorem recorded_uniform (k : ℕ) :
    ∀ᶠ t in g, ∀ u : List Signal.Mark, ∀ {j n : ℕ} (hn : n ≤ S t) (hj : j^2 ≤ n)
      (hi : sites j u ⊆ box n) (i : I) (x : X) (b : ℕ), b ≤ k →
      coeff b (recorded d mark u t j i x) =
      coeff b (Insert.pair (Advance.panel_read hκ p.lower p.F t x (p.R t) hn)
        (product j u mark ∘ project hi)
        (crop hj (Cell.value hκ p.lower (d.columnAt (B i)) t x (p.R t) (j^2))) *
        reference p mark u t x) := by
  filter_upwards [shows p k,p.geometry.positions] with t ht hp u j n hn hj hi i x b hb
  have hq : Z t = p.q t (p.R t) := congrArg Z hp.symm
  have he : Update.average ((Q₀) t).positive (S t) =
      Update.average (positive (p.lower t (p.R t)) hκ) (S t) := by
    have h : ∀ {q₁ q₂ : Letters A} (a : ∀ S z, 0 < entries q₁ S z)
        (b : ∀ S z, 0 < entries q₂ S z), q₁ = q₂ →
        Update.average a (S t) = Update.average b (S t) := by
      intro q₁ q₂ a b e
      subst q₂
      rfl
    exact h _ _ hq
  let g := fun a => field d t j (core j u a) i x
  have hh := ht.pair ((Q₀) t) x (product j u mark) g hi hn j
  rw [he] at hh
  exact coefficient_mul hh (fun _ _ => rfl) b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Branch

/-! The same unconditioned expansion gives the slot series and
the moving comparison. A second real marginal enters only through
linear raw records, the pair normalization and endpoint recovery. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter WordJet PowerSeries
open Reference (Letters)
open Meet.Mixing (mean)
open scoped Classical

namespace Panel

variable {A X σ τ : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : τ → Panel A) (U : ℤ → Reference.Expansion σ A X)
    (s : τ → σ) (n : τ → ℤ) (p : τ → Letters A) (x : τ → X)
    (hq : ∀ i, (T i).Positive (base ∘ Profile.test U (s i) (n i)))
    (hu : ∀ i, (T i).Positive (mean (p i) (T i).sites))

local notation "G" => fun i => Profile.test U (s i) (n i)
local notation "P" => fun i => mean (p i) (sites (T i))
local notation "Q" => fun i => base ∘ G i
local notation "W" => fun i => ordinary (T i) (G i) (P i)
  (test_graded U (s i) (n i)) (hq i) (hu i)
local notation "V" => fun i => (Arm.Ordinary.table (W i) (x i))

variable {l : Filter τ} {a z Z F : τ → ℝ} {D : ℕ} {B K L c γ : ℝ}

theorem terminal (ha : Meet.PositiveScale l a) (hB : 1 ≤ B) (hK : 0 ≤ K)
    (hl : ∀ᶠ i in l, ((T i).legs.card:ℝ) ≤ L * Meet.window a i)
    (hz : ∀ᶠ i in l, (T i).Restores (P i) (z i) (Meet.depth a D i) B K c)
    (hZ : ∀ᶠ i in l, (T i).Restores (Q i) (Z i) (Meet.depth a D i) B K c)
    (hi : ∀ j d : ℕ, ∀ᶠ i in l, (V i).Individual (Real.sqrt (a i))⁻¹ j d (Real.sqrt (a i))⁻¹)
    (hγ : 0 ≤ γ) (hF : ∀ᶠ i in l, 0 ≤ F i ∧ 1 + F i ≤ Real.exp (γ * Meet.depth a D i))
    (he : ∀ R : ℕ, ∀ᶠ m in atTop, ∀ᶠ i in l, (V i).Raw m (F i) (a i ^ R)) :
    Meet.Marker.Word l a D V z L B K c := by
  have h₁ : ∀ᶠ i in l, Meet.Marker.Restored (V i) (z i) (Meet.depth a D i) B K c :=
    hz.mono fun i h => restored _ _ _ _ (hq i) (hu i) _ h
  have h₂ : ∀ᶠ i in l, Subword (V i).atoms (V i).q (V i).legs
      (fun o j => |coeff 0 ((V i).leg o j).f|) (2*B) :=
    hZ.mono fun i h => Table.actual_subword (actual_restored _ _ _ _ (hq i) (hu i) _ h)
  have h₃ : WordJet.Records l a V L (2*B) D γ F :=
    ⟨one_le_mul_of_one_le_of_one_le (by norm_num) hB,hl,
      (h₁.and h₂).mono fun _ h => h.1.second hB h.2,hi,hγ,hF,he⟩
  exact ⟨hB,hK,hl,h₁,h₂,(h₃.window ha).moment,(h₃.window ha).variation⟩

theorem transfer (ha : Meet.PositiveScale l a) (h : Meet.Marker.Word l a D V z L B K c) :
    let u := fun i => Meet.Graph.magnetic (V i) (z i) (2*B)
    (∀ i, (u i).series = (T i).series (G i) (x i)) ∧
    Meet.Graph.Transfer l a u (L * Real.log (2*B*(1+K))) c D :=
  ⟨fun i => slot _ _ _ _ (hq i) (hu i) _ _ _,Meet.Graph.magnetic_transfer ha h⟩

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end

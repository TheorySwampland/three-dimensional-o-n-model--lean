module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Each
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Ready

/-! Use the same visit parameters for the screened and the truncated expressions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {Z T P N Y₁ Y₂ Z₁ Z₂ ε η C₀ C₁ K₀ K₁ δ γ : ℝ} {j b₀ : ℕ}

variable {S₀ : LatticeFamily} {p₀ : RealTest} {Y₀ : Shell ν B G}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp}

def Visits (_s : Scene hν hS hp) (Y₀ : Shell ν B G) (e p D : ℝ) (O : Set (FieldLaw 2))
    (f : Frame → Window → ℝ → ℝ → Prop) :=
  Distance.Each Y₀ e p D
    (fun F _ w M a _ _ m => Drift F M a p D → Shelter.Visit ν S₀ p₀ O F w.f → f F w a m)

def Cutoff (s : Scene hν hS hp) (Y₀ : Shell ν B G) :=
  ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀,
    ∀ j : ℕ, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ p ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
        Visits s Y₀ e p D O (fun F w a m => Shrunk F w j a m C K)

def Settled (s : Scene hν hS hp) (Y₀ : Shell ν B G) :=
  ∃ ε > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀,
    ∀ j : ℕ, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧

      ∀ p ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
        Visits s Y₀ e p D O (fun F w a m => Gain F w j a m ε C K)

theorem cutoff (hc : Compact s) :
    ∃ B₀ ≥ (1:ℝ), ∀ B ≥ B₀, ∃ η₀ > (0:ℝ),
      ∀ Y₀ : Shell ν B s.initial.g, Y₀.η ≤ η₀ → Cutoff s Y₀ := by
  obtain ⟨B₀,h₀,h⟩ := hc
  refine ⟨B₀,h₀,fun B hb => ?_⟩
  obtain ⟨η₀,hη,h⟩ := h B hb
  refine ⟨η₀,hη,fun Y₀ hy => ?_⟩
  obtain ⟨C,hC,V,hV,h⟩ := h Y₀ hy
  refine ⟨C,hC,V,hV,fun e he j => ?_⟩
  obtain ⟨O,ho,ht,h⟩ := h e he j
  refine ⟨O,ho,ht,fun p hp D hd => ?_⟩
  obtain ⟨K,hK,N,h⟩ := h p hp D hd
  refine ⟨K,hK,N,?_⟩
  intro F hF w M a q l m hn hm hw
  apply h F hF w M a q l m hn hm
  cases hF
  exact hw

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

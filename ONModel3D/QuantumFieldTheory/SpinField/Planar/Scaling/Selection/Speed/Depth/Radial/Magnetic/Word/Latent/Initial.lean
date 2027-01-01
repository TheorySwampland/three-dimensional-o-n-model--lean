module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Chain

/-! Bound the four entries of the recorded step by the uniform whole-cylinder estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent

open Critical Reference Finset PowerSeries WordJet
open Magnetic.Word.Profile (test unitSeries base)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Cross (Push)
open Magnetic.Word.Random (Kernel)
open Meet.Reading (project)
open scoped Classical

variable {A X I : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Finset Site} {U : ℤ → Reference.Expansion ℕ A X}
    {s d k N : ℕ} {n : ℤ} {x : X}

open Magnetic.Word.Survey (sparseCost Sheet innerSheet push_project)
open Magnetic.Word.Screen (On Tied)
variable {Ω : Type} [Fintype Ω] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : Ω → Sheet N A} {b : Ω → I} {q : Letters A} {p : Ω → ℝ}
    {F : Kernel (↥S → A) I} {a : S ⊆ box (2*N)} {d₀ : I → Direction} {δ : ℝ}


variable {J : Type} [Fintype J] {c : Ω → J}
    {G : Kernel (↥S → A) J}

variable {B : Type} [Fintype B] {r : Ω → B} {D : Kernel (↥S → A) B}

variable {L : Kernel ((↥S → A) × B) I} {R : Kernel ((↥S → A) × B) J}

theorem Joint.initial (h : Joint p f r b c q a D L R)
    (he : Reads (entries q S) U s n)
    {M : ℝ} (hb : ∀ {Y : Type} [Fintype Y] (F : Kernel (↥S → A) Y),
      sparseCost F.mass U s n x k d ≤ M) :
    Shield.Initial univ (outcome q (triple D L R)) (stage D L R U s n x) 0 k d M := by
  let W := stage D L R U s n x
  have hv (F : (B × I × J) → Direction) :
      Shield.size univ (outcome q (triple D L R)) k d F =
        Shield.size univ p k d (fun y => F (r y,b y,c y)) :=
    (h.main.push (fun y => testNorm k 1 (F y)^d)).symm
  refine ⟨size he (hb _),?_,?_,?_⟩
  · exact (hv (fun y => (W y).near 0)).trans_le (h.base.expense he (hb _))
  · exact (hv (fun y => (W y).full 0)).trans_le (h.earlier.expense he (hb _))
  exact (hv (fun y => (W y).added 0)).trans_le (h.inside.expense he (hb _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end

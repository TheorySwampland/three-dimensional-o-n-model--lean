module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Price

/-! The complete finite comparison at a specified depth. Its inputs are uniform in the shell, readout spaces and choice of probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


open MeasureTheory NonGaussian StatisticalMechanics WordJet
open Recovery.Layer.Band.Tree (power word pair word_measurable)
open Meet.Separation (remote measurable_remote)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Magnetic.Word.Random (Paid)
open Magnetic.Word.Cross (extended_mix later)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
    {K : Reference.Channel (width m) A} {q : Letters A}
    (hi : Meet.Mixing.Interior K)


open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (shell)
open Magnetic.Word.Probe (Reads)
open Meet.Erase (inputs)
open Magnetic.Word.Survey (ring)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {l : Filter ℕ} {T : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
    {I J : Type} [Fintype I] [Fintype J]
    {S : Finset Site} (a : inputs K (ring u H) t ⊆ S)
    {F : (↥S → A) → I → ℝ} {G : (↥S → A) → J → ℝ}

open Magnetic.Word.Survey (LocalDensity Projects Ancestor sparseCost)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Screen (order)
variable {C₀ S₀ R₀ : ℝ} {M p h : ℕ}

def Costs (U : ℤ → Reference.Expansion ℕ A X) (s j k p B : ℕ) (R : ℝ) :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ S ⊆ box (Probe.size B j), ∀ {I : Type} [Fintype I]
    (F : Kernel (↥S → A) I), sparseCost F.mass U s (-(j:ℤ)) x k p ≤ exp (R*j)

def Starts (q : Letters A) (U : ℤ → Reference.Expansion ℕ A X)
    (B m s j k n : ℕ) (C : ℝ) :=
  ∀ x : X, ‖x‖ ≤ 1 →
    ∃ W P, LocalDensity q (order k) (radius B m j) (small j) (exp (C*(1+j:ℝ))) W P ∧
      Projects q (U (-(j:ℤ))) s x (order k) (radius B m j) (base j ^ n) W P

def Claim (K : Reference.Channel (width m) A)
    (U : ℤ → Reference.Expansion ℕ A X) (k p M B s j : ℕ) :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ (t H : ℕ) (u : Site), j^3 ≤ H → t+1 ≤ B*j →
    (H:ℝ) ≤ exp (B*(j:ℝ)) → ‖u‖ ≤ exp (B*(j:ℝ)) →
  ∀ S ⊆ box (Probe.size B j), ∀ a : inputs K (ring u H) t ⊆ S,
  ∀ {I J : Type} [Fintype I] [Fintype J]
    (F : (↥S → A) → I → ℝ) (G : (↥S → A) → J → ℝ), Survey.Sides m t H u F G →
    Survey.determinant K a F G U s (-(j:ℤ)) x k p ≤ exp (- (M:ℝ) * j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Layer

/-! Each scalar cylinder coefficient is exactly consistent under enlarging its finite input. -/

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

def Consistent (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ (s : ℕ) (n : ℤ) (d : ℕ) (x : X) {S T : Finset Site} (h : S ⊆ T) (f : (↥S → A) → ℝ),
    (∑ y, f y * U n S y s d (fun _ => x)) =
      ∑ y, f (project h y) * U n T y s d (fun _ => x)

open Meet.Detection (signal)
open Meet.Resolvent (Sequence)
open Meet.Posterior (Base)

theorem consistent {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Meet.Reading.Tests A E) (u : Base ℕ V (E →L[ℝ] ℝ))
    (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))) :
    Consistent (B.cylinders.words u r) := by
  intro s n d x S T h f
  let φ := signal u r n s d (fun _ => x)
  have he := congrArg φ (B.expand_refine h f)
  simp only [Meet.Reading.Tests.expand,map_sum,map_smul,smul_eq_mul] at he
  exact he

def density (F : Kernel (↥S → A) I) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (n : ℤ) (x : X) (i : I) :=
  unitSeries (test U s n (fun y => F.mass y i)) x

def average (F : Kernel (↥S → A) I) (g : I → ℝ) (y : ↥S → A) :=
  ∑ i, F.mass y i * g i

omit [Fintype A] in
theorem average_bound (F : Kernel (↥S → A) I) {g : I → ℝ} (hg : ∀ i, |g i| ≤ 1) (y : ↥S → A) :
    |average F g y| ≤ 1 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => ?_).trans_eq (F.one y))
  rw [abs_mul,abs_of_nonneg (F.nonneg ..)]
  exact mul_le_of_le_one_right (F.nonneg ..) (hg i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end

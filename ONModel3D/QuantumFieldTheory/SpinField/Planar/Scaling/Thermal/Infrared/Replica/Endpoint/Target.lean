module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Perturb

/-! It suffices to approximate two explicit magnetic vectors.
The first uses a dipole split of a neutral word. The second is a
determinant in a fixed buffered annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint

open Filter
open scoped Topology InnerProductSpace

open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress Stress.Geometry
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer (step mass shrink)
open Dose.Leg (Magnetic pole normalized flip)
open Dose.Leg.Insert (site site_radius action unit prepare buffer)
open Dose.Neutral (wedge)
open Dose.Neutral.Dipole (vacuum emptyWord)
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Thermal.Crossing.Spectrum} {Δ d e : ℝ}
    {x y : Magnetic K Δ} {i : Fin 3} {k : ℕ} {b : Bool}

open Expansion (Admissible Perturb)
open Dose.Neutral.Fourier (Label Cut)
open Channel (ground)
variable {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Magnetic K Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}

def split (K : Kernel 2) (Δ : ℝ) {n : ℕ} {b : Label (n+1)} (c : Cut b) :=
  c.pair.mean K Δ • c.mixed K Δ -
    ⟪vacuum K Δ,c.mixed K Δ⟫_ℝ • c.pair.read K Δ

theorem split_read {n : ℕ} {b : Label (n+1)} (c : Cut b) (x : Magnetic K Δ) :
    ⟪x,split K Δ c⟫_ℝ = ⟪x,c.mixed K Δ⟫_ℝ * c.pair.mean K Δ -
      ⟪x,c.pair.read K Δ⟫_ℝ * ⟪vacuum K Δ,c.mixed K Δ⟫_ℝ := by
  rw [split,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  ring

structure Target (h : Dose.Leg.Geometry K Δ) (e : ℝ)
    (f : F →ₗ[ℝ] Magnetic K Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ) : Prop where
  unit : ∃ A, f A = vacuum K Δ ∧ ∀ j, Tendsto (fun i => R j i A) atTop (𝓝 0)
  word : ∀ n (b : Label n), Admissible f R (b.read K Δ)
  insert : ∀ n (b : Label (n+1)) (c : Cut b),
    Perturb f R (c.rest.read K Δ) (split K Δ c)
  cross : ∃ i : Fin 3, ∀ᶠ k in atTop, ∀ b, Perturb f R (ground h e)
    (derivative (vacuum K Δ) (column K Δ i k b) (ground h e))

theorem Target.leg (r : Bond.Radial Q Δ μ) {h : Dose.Leg.Geometry r.K Δ}
    {f : F →ₗ[ℝ] Magnetic r.K Δ} (hw : WordBound Q) (H : Target h e f R) :
    Expansion.Leg h e f R := by
  refine ⟨H.unit,H.word,?_,?_⟩
  · intro n b c
    simpa only [split_read] using (H.insert n b c).read
  intro d
  obtain ⟨i,hi⟩ := H.cross
  refine ⟨i,hi.mono fun k hk b => ?_⟩
  exact ⟨_,((hk b).smul (weight Δ d e)).read,fun x _ => value r h hw i d e k b x _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint
end

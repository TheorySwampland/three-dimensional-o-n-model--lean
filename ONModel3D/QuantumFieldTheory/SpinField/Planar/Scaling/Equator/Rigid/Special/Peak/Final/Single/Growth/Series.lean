module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Mild
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Line.Control
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only the rough interpolation order may depend on the ratios of apertures. No such ratio enters the final growth exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
variable {s : Schedule ν B} {J E : ℝ}


namespace Mild

theorem moment (C b : ℝ) (n : ℕ) :
    Mild (fun x => Points.price C ((exp (-b*x))^2) n) := by
  have h : Mild (fun x => 64 / (exp (-b*x))^2) := by
    simpa only [div_eq_mul_inv,neg_mul,exp_neg,inv_pow,inv_inv] using
      (fixed 64).mul ((rate b).pow 2)
  unfold Points.price
  exact ((h.pow n).mul (fixed _)).mul (fixed _)

theorem crude (C b : ℝ) : Mild (fun x => rough C ((exp (-b*x))^2)) :=
  ((fixed _).add (moment C b 2)).add ((moment C b 4).add (moment C b 4))

theorem guard (s : Schedule ν B) (u : ℝ) :
    Mild (fun x => guardPrice s (exp (-u*x))) := by
  have he : Mild (fun x => (exp (-u*x))^(-(4:ℝ))) := by
    convert rate (4*u) using 1
    funext t
    rw [← exp_mul]
    congr 1
    ring
  exact (fixed _).mul he

theorem series (s : Schedule ν B) (C K b u γ : ℝ) :
    ∃ R ≥ (1:ℝ), ∀ᶠ x : ℝ in atTop,
      2*(rough C ((exp (-b*x))^2)+K) ≤ exp (R*x) ∧
      roughRead s K (exp (4*(γ*x))) (exp (-u*x)) (rough C ((exp (-b*x))^2)) ≤ exp (R*x) := by
  have h₀ : Mild (fun x => exp (4*(γ*x))) := by simpa only [mul_assoc] using rate (4*γ)
  have h₁ := (crude C b).add (fixed K)
  have h₂ := (fixed 2).mul h₁
  have h₃ : Mild (fun x => roughRead s K (exp (4*(γ*x))) (exp (-u*x))
      (rough C ((exp (-b*x))^2))) := by
    unfold roughRead
    exact (((fixed _).mul (guard s u)).mul h₁).add (h₀.mul ((fixed _).mul h₂))
  simpa only [max_le_iff] using (h₂.max h₃).bound

end Mild

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

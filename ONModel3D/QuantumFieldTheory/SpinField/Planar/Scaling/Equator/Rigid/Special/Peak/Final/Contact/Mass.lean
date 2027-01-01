module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Contact.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Mild
import Mathlib.Tactic.Positivity

/-! Contact continuity at the physical lattice centre.
Both factors use the same source, spin weight, and scalar
counterterm, even before taking a limiting law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Contact

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile (bump bump_smooth bump_compact bump_deriv_support smooth_zero smooth_deriv)
variable {c d : Point 2} {B C D A H J K R E M U V h : ℝ}

open Single (Panel Base Step)
open Source.Expansion (Schedule affine)

variable {n m k : ℕ} {s₀ : Schedule F.ν B}
    {a q l N P Z Y z r : ℝ} {f g : Point 2 → ℝ}

variable {S T : ℝ}

theorem comparison (p : Panel F w s₀ n m k a q l C J E K D N P H V U A)
    (h : Facts F w t s c s₀ V U) (hs : a ≤ S) (hd : 0 ≤ D)
    (hy : Smooth F.ν Y) (hz : Optics.Constants F.ν Z) :
    Pair (distance c) (cost B H U D S Y Z)
      (Diagonal.mass F w t s c) (Diagonal.mass F w t s 0) := by
  have h₁ := field_pair h p.scale
  have h₂ := length_pair h p.scale hy.one hy.bound hy.variation
  have h₃ := (length_pair h p.scale hz.price.1 hz.slope hz.change).neg
  have h₄ := counter_pair p h hs hd hz
  have h₅ := point_pair p h.left h.right (by unfold distance; positivity) h.common
  have hh := (((h₂.mul h₁).add (h₄.mul (h₃.mul h₁))).mul h₅).neg
  simp only [Diagonal.mass,singleMass,endpoint,charge,drive,Frame.position_zero]
  exact hh

theorem continuity (p : Panel F w s₀ n m k a q l C J E K D N P H V U A)
    (hh : Single.Data F w s T R (B-1) V U) (ht : t ∈ Icc (0:ℝ) T)
    (hs : a ≤ S) (hd : 0 ≤ D) (hy : Smooth F.ν Y) (hz : Optics.Constants F.ν Z)
    (hr : h ≤ R) :
    Diagonal.Contact F w t s h (cost B H U D S Y Z * h^(1/2:ℝ)) := by
  intro c hc
  have h₀ := comparison p (facts p hh ht (hc.trans hr)) hs hd hy hz
  exact h₀.change.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (norm_nonneg _) hc (by norm_num)) h₀.nonnegative)

theorem mild (B R K S Y Z : ℝ) :
    Single.Mild (fun x => cost B (exp (R*x)) (K*exp (K*x)) (exp (4*x)) S Y Z) := by
  unfold cost paired
  repeat' first
    | apply Single.Mild.add
    | apply Single.Mild.mul
    | apply Single.Mild.pow
    | exact Single.Mild.rate _
    | exact Single.Mild.fixed _

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

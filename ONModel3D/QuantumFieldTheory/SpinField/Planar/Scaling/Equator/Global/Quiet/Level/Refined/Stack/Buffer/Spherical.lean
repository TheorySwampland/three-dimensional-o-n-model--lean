module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Only membership near each of two fixed spherical points is tested.
The protecting domains can be chosen to be small spherical disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Filter MeasureTheory Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Latitude (widths)
open Strong.Hinge (arc zone Display Paid Priced Average)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {a j u v t m n s b c : ℝ}
    {X Z : Set ℂ} {R : Portal.Rigid} {f g : Biarc.Frame}

open Portal (above)

structure Spherical (a s t v m n : ℝ) (X Z : Set ℂ) (R : Portal.Rigid) : Prop where
  left_anchor : -(3/4:ℝ) ≤ R (triple √(1-a^2) (-a) 0) 0
  right_anchor : -(3/4:ℝ) ≤ R (triple √(1-a^2) a 0) 0
  left : ∀ z : ℂ, ‖stereo z - R (triple √(1-a^2) (-a) 0)‖ < a/10^30 →
    z ∉ Z ∧ (z ∈ X ↔ above a t m (-a) (R.symm (stereo z)))
  right : ∀ z : ℂ, ‖stereo z - R (triple √(1-a^2) a 0)‖ < a/10^30 →
    z ∉ Z ∧ (z ∈ X ↔ above a v n a (R.symm (stereo z)))
  fill : ∀ z ∈ Pencil.base a s \ closure X,
    ‖stereo z - R (triple √(1-a^2) (-a) 0)‖ < a^8 ∨
    ‖stereo z - R (triple √(1-a^2) a 0)‖ < a^8

theorem patch (w : Seamless M) (ha : Pencil.Small a)
    (h : -(3/4:ℝ) ≤ R (triple √(1-a^2) j 0) 0)
    (hz : ∀ z : ℂ, ‖stereo z - R (triple √(1-a^2) j 0)‖ < a/10^30 →
      z ∉ Z ∧ (z ∈ X ↔ above a t m j (R.symm (stereo z))))
    (hf : f.base = R (triple √(1-a^2) j 0))
    (he : ∀ z : ℂ, z ∈ arc f u ↔ above a t m j (R.symm (stereo z))) :
    Patch M a u X Z (f.disk (a/10^30)) f := by
  have hl : a/10^30 ∈ Ioc (0:ℝ) (1/100) :=
    ⟨div_pos ha.1 (by norm_num),by linarith only [ha.2]⟩
  rw [← hf] at h hz
  refine ⟨f.disk_bounded h hl.2,f.disk_open _,Strong.Hinge.disk_seam w h hl,
    Set.disjoint_left.mpr fun z h' => (hz z h').1,h,Subset.rfl,?_⟩
  exact Set.ext fun z => and_congr_left fun h' => (hz z h').2.trans (he z).symm

theorem apart (ha : 0 < a)
    (hf : f.base = R (triple √(1-a^2) (-a) 0))
    (hg : g.base = R (triple √(1-a^2) a 0)) :
    Disjoint (f.disk (a/10^30)) (g.disk (a/10^30)) := by
  apply Set.disjoint_left.mpr
  intro z h₁ h₂
  change ‖stereo z - f.base‖ < a/10^30 at h₁
  change ‖stereo z - g.base‖ < a/10^30 at h₂
  rw [norm_sub_rev] at h₂
  have hy := dist_triangle g.base (stereo z) f.base
  simp only [dist_eq_norm] at hy
  have hu := hy.trans_lt (add_lt_add h₂ h₁)
  rw [hf,hg,← map_sub,R.norm_map] at hu
  have ht := (component _ 1).trans_lt hu
  change |a - -a| < _ at ht
  linarith only [ha,(abs_lt.mp ht).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end

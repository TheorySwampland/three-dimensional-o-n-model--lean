module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Balance.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Fixed.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Target
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use the same profile on the end of one visit and
the beginning of the next. The zero extensions are only
needed to make the coefficients measurable globally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Balance

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Peak.Exchange (dilation Joint)
open Elapsed (mask difference)
variable {n x C D J K H : ℝ} {a : ℝ → ℝ → ℝ}

open Peak (Sample)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ δ C₀ : ℝ} {z : Sample}

def chart (o : Scene hν hS hp) (r : Rates) (L R : ℝ) (j : ℕ) (a : ℝ) :=
  Pole.value o r L R j 0 a + Fixed.extend (Fixed.extra o r L R j) a

def Link (o : Scene hν hS hp) (r : Rates) (γ D : ℝ) (z : Sample) :=
  let M := o.depth z.L z.R z.j
  let F := o.frame r z.L z.R z.j
  let w := o.window r z.L z.R z.j
  ∀ a ∈ Peak.Exchange.band (γ*M),
    |entry F w (r.b_x*M) (exp (-(r.b_h*M))) 1 a - chart o r z.L z.R (z.j+1) a| ≤
      D*exp (-(2*(γ*M)))

def Linked (o : Scene hν hS hp) (r : Rates) (γ : ℝ) :=
  o.Fixed (chart o r) ∧
    (∃ C, o.Covered γ C (chart o r)) ∧
    (∃ D ≥ (1:ℝ), o.Late (Link o r γ D)) ∧
    (∃ K ≥ (1:ℝ), o.Late (Fixed.ScalarPrice o r γ K))

theorem linked (h₁ : Pole.General o) (h₂ : Seam.General o)
    (h₃ : Seam.Pressure o) (h₄ : Seam.Delay o) :
    o.Uniform (Linked o) := by
  obtain ⟨d,hd,c,hc,g⟩ := Scene.uniform_and h₁ (Scene.uniform_and h₂ (Fixed.price h₃ h₄))
  refine ⟨d,hd,c,hc,fun r hr => ?_⟩
  filter_upwards [g r hr,self_mem_nhdsWithin] with γ hi hγ
  obtain ⟨⟨A,hA,hu,hv,hw⟩,⟨B,hB,hb⟩,K,hK,D,hD,hm,hh⟩ := hi
  refine ⟨Fixed.profile hu hm hγ,⟨_,Fixed.covered hv hD hm⟩,
    ⟨A+B,by linarith only [hA,hB],?_⟩,K,hK,hh⟩
  refine (hw.and hb).mono ?_
  rintro z _ ⟨hp₁,hp₂⟩ a ha
  have he := (exp_pos _).trans_le ha.1
  rw [chart,Fixed.positive _ he,entry,add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hp₁ a ha) (hp₂ a ha))

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

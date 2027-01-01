module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Fixed.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Limit
import Mathlib.Tactic.Positivity

/-! Combine the two weighted prices at a single visit,
and pay for the pressure control at every intermediate time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame)
open Seam (Priced)
open scoped Topology

namespace Fixed

variable {f g : ℝ → ℝ} {C D x y a : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {γ : ℝ}

variable {z : Sample}

def extra (s : Scene hν hS hp) (r : Rates) (L R : ℝ) (j : ℕ) :=
  Seam.value s r L R j 0

def ScalarPrice (s : Scene hν hS hp) (r : Rates) (γ C : ℝ) (z : Sample) :=
  let M := s.depth z.L z.R z.j
  let F := s.frame r z.L z.R z.j
  let w := s.window r z.L z.R z.j
  ∀ t ∈ Icc (0:ℝ) 1, Priced (C*s.size z) (2*(γ*M)) (Seam.P F w t)

def Price (s : Scene hν hS hp) (r : Rates) (γ : ℝ) :=
  ∃ C ≥ (1:ℝ), ∃ D ≥ (1:ℝ), Mark s γ D (extra s r) ∧ s.Late (ScalarPrice s r γ C)

theorem price (hp' : Seam.Pressure s) (hd : Seam.Delay s) : s.Uniform (Price s) := by
  obtain ⟨d,h₁,c,h₂,h⟩ := Scene.uniform_and hp' hd
  refine ⟨d,h₁,c,h₂,fun r hr => ?_⟩
  filter_upwards [h r hr] with γ hh
  obtain ⟨⟨C,hc,hp⟩,D,hd,hd'⟩ := hh
  refine ⟨C,hc,C+D,hc.trans (le_add_of_nonneg_right (zero_le_one.trans hd)),?_,hp⟩
  exact (hp.and hd').mono fun z _ h => add (h.1 0 ⟨le_rfl,zero_le_one⟩) h.2

theorem regular_extra (r : Rates) (hz : s.Valid z) (hn : s.threshold ≤ z.depth) :
    ContinuousOn (extra s r z.L z.R z.j) (Ioi 0) := by
  have hρ : 0 < (s.frame r z.L z.R z.j).ρ := pow_pos (exp_pos _) 2
  have hw : 0 < (s.window r z.L z.R z.j).f := exp_pos _
  obtain ⟨_,_,hA⟩ := Scene.interior hz hn
  exact (positive_P hν hρ hA hw 0).add (positive_B hν hρ hA hw 0 _)

theorem covered {u : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hu : s.Covered γ C u) (hd : 1 ≤ D) (hm : Mark s γ D (extra s r)) :
    s.Covered γ (C+D*(s.R.K+2))
      (fun L R j a => u L R j a + extend (extra s r L R j) a) := by
  refine ((Scene.Late.depth s s.threshold).and (hu.and hm)).mono ?_
  rintro z hz ⟨hn,h₁,h₂⟩
  exact endpoint h₁ h₂ (mul_le_mul_of_nonneg_left
    (Rate.size_upper hz (Scene.interior hz hn).1) (zero_le_one.trans hd))
    (regular_extra r hz hn)

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The averaged derivative of the central scalar at
one late observation. The whole interval uses the same
aperture and the same untranslated frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource Pricing)
open Source.Representation
open Source.Lattice (siteAt)
variable {B C D K : ℝ}

open Equator.Quiet.Profile.Insertion (kernel kernel_zero)
variable {E h M D₀ E₀ : ℝ} {c : Point 2}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {δ d δ₀ γ C₀ V L J : ℝ}
open Peak (Sample)
open Optics (Moderate)

def Reading (o : Scene hν hS hp) (r : Rates) (γ C : ℝ) (z : Sample) :=
  let M := o.depth z.L z.R z.j
  let F := o.frame r z.L z.R z.j
  let w := o.window r z.L z.R z.j
  let h := exp (-(r.b_h*M))
  ∀ s ∈ Peak.Exchange.band (γ*M),
    |Pole.H F w h 0 s - Pole.H F w h 1 s - ∫ t in (0:ℝ)..1, Phase.averaged F w h t s| ≤
      C * exp (-(2*(γ*M)))

theorem reading (hb : Optics.Constants ν B) (hk : 1 ≤ K) (hc : Boundary.Controlled K)
    (hJ : 0 ≤ J) (hl : Rate.Growth B 1 1 L)
    (h₀ : ∀ m ≥ (1:ℝ), loss B (exp m) J ≤ exp (L*m))
    (hr : o.Room r d C₀) (hv : 1 ≤ V) {z : Sample} (hz : o.Valid z)
    (hn : o.threshold ≤ z.depth) (hw : Rate.WardAt o r B V δ z)
    (hp' : Separated (o.frame r z.L z.R z.j) (B^2) J)
    (hm : M = o.depth z.L z.R z.j)
    (p₀ : Rate.Scale L 1 1 M (δ*r.b₂/10^6*M) (r.b_f*M) (r.b_h*M) (r.b_x*M)
      (r.b_x*M) (γ*M)) (he : K ≤ exp (r.b_x*M))
    (hf : 8000000 ≤ exp (r.b_f*M)) : Reading o r γ (V+1) z := by
  subst M
  let F := o.frame r z.L z.R z.j
  let w := o.window r z.L z.R z.j
  let M := o.depth z.L z.R z.j
  let E := exp (r.b_x*M)
  let d₀ := exp (δ*r.b₂/10^6*M)
  let e₀ := exp (8*δ*r.b₂*M)
  obtain ⟨hM,_,hA⟩ := Scene.interior hz hn
  have hρ : 0 < F.ρ := pow_pos (exp_pos _) 2
  have hu : w.u ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hr.inner.1.le) hM)⟩
  have he' : e₀ = exp (8000000*(δ*r.b₂/10^6*M)) := by unfold e₀; congr 1; ring
  have hh : Boundary.Room w B E d₀ e₀ M := by
    rw [he']
    exact p₀.room hl rfl
  have hw' : Boundary.Shell w E := p₀.shell hu rfl
  have h₁ := one_le_two.trans p₀.deep
  have ht : ∀ t ∈ Icc (0:ℝ) 1, exp t ≤ E := fun _ hu => exp_le_exp.mpr (hu.2.trans h₁)
  intro a ha
  refine le_trans ?_ (absorb p₀ hv (h₀ _ h₁))
  refine averaged hρ hA hν hw'.pos (exp_pos _) ht ?_ hh hk hc (p₀.slope he) hJ hp' hw
  intro t h₂ y hy
  exact ready p₀ hb h₂ ha hw' hf ((Phase.offset_le F hy).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg z.j))))

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

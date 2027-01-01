module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Contact.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Insert the four actual price estimates at a single
visit, using the same scalar trajectory and both curvature
gates of the physical window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r₀ v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
variable {B G : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ C₀ L M T : ℝ}
open Peak (Sample)
open Peak.Exchange (band band_mono)

variable {d e q θ C₁ : ℝ}

def Error (o : Scene hν hS hp) (r : Rates) (γ C : ℝ) (z : Sample) :=
  let M := o.depth z.L z.R z.j
  let F := o.frame r z.L z.R z.j
  let w := o.window r z.L z.R z.j
  ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Peak.Exchange.band (γ*M),
    |residual F w (r.b_x*M) (exp (-(r.b_h*M))) t s| ≤ C*exp (-(2*(γ*M)))

set_option maxHeartbeats 1200000 in
theorem sample {z : Sample}
    (hb : Optics.Constants ν B) (a : Order r d L) (b : Small r L T J γ δ)
    (ht : τ ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) (1/2)) (hδ : 2*δ ≤ ε)
    (hu : ∀ M ≥ (0:ℝ), (exp (-r.b₂*M))^(-τ) ≤ exp (r.b_x*M/100))
    (hz : o.Valid z) (hn : o.threshold ≤ z.depth)
    (hm : M = o.depth z.L z.R z.j) (hx : 80 ≤ r.b_x*M) (hq : 2 ≤ r.b_h*M)
    (h₁ : Reading o r (4*r.b_x) L z) (h₂ : Reading o r γ L z)
    (h₃ : Outside o r γ T ε z) (h₄ : Final.Contact.Bound o r γ J z) :
    Error o r γ (constant B τ δ) z := by
  subst M
  obtain ⟨hM,_,hA⟩ := Scene.interior hz hn
  have hh := a.budget b hM hx
  let M := o.depth z.L z.R z.j
  let F := o.frame r z.L z.R z.j
  let w := o.window r z.L z.R z.j
  intro t hv σ hσ
  have hw : 0 < w.f := exp_pos _
  have hρ : 0 < F.ρ := pow_pos (exp_pos _) 2
  have hi : w.u ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr a.hole.le) hM)⟩
  have hr : exp (-(r.b_h*M/2)) ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (by linarith only [hq])⟩
  refine payment (L := L) (T := T) (ε := ε) ?_ hh hν hρ hA hw (hu _ hM) hq
    (h₄ σ hσ t hv _ (Ioc_subset_Icc_self hr))
  have hc := h₁ t hv σ (Peak.Exchange.band_mono (by
    linarith only [hh.small,hx]) hσ)
  rw [mul_assoc (4:ℝ) r.b_x] at hc
  exact ⟨⟨hx,hh.small,hv,hσ⟩,Nat.cast_nonneg _,a.cut hM hx,hi,ht,hd,hδ,hr,
    hc,h₂ t hv σ hσ,hb,(exp_pos _).le,h₃ t hv σ hσ⟩

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

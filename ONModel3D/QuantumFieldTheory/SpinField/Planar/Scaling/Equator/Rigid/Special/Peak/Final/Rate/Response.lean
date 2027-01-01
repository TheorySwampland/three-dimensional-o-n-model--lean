module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the integrated exchange on the actual lattice
and retain the window of the larger annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Rate

open Final.Boundary

variable {B J₀ K m n R h G C A ε L J κ M : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {δ d δ₀ δ₁ γ C₀ T : ℝ}

open Peak

variable {V : ℝ}

def discrepancy (s : Scene hν hS hp) (r : Rates) (z : Sample) (t a : ℝ) :=
  let F := s.frame r z.L z.R z.j
  let w := s.window r z.L z.R z.j
  let n := r.b_x*s.depth z.L z.R z.j
  (∫ x, Source.Cap.window n (atPoint a x) * Spatial.left F w t a x) -
    (∫ x, Source.Cap.window n (atPoint a x) * Seam.k F w (shiftTime t a x) a x) -
    s.diff r z.L z.R z.j t a

def Response (s : Scene hν hS hp) (r : Rates) (γ C : ℝ) (z : Sample) :=
  let M := s.depth z.L z.R z.j
  ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (exp (-(r.b_x*M))) (exp (r.b_x*M)),
    |discrepancy s r z t a| ≤ C*exp (-(2*(γ*M)))

set_option maxHeartbeats 1200000 in
theorem Parameters.response (p₀ : Parameters ν B J₀ K C L T J κ)
    (hr : s.Room r d C₀) (hv : 1 ≤ V) {z : Sample} (hz : s.Valid z)
    (h₀ : s.threshold ≤ z.depth) (h₁ : WardAt s r B V δ z)
    (h₂ : SingleAt s r T κ z) (h₃ : Gate s r z)
    (hM : M = s.depth z.L z.R z.j)
    (a : Scale L (T+1) J M (δ*r.b₂/10^6*M) (r.b_f*M) (r.b_h*M) (κ*r.b_x*M)
      (r.b_x*M) (γ*M))
    (hk : K ≤ exp (κ*r.b_x*M)) (he : T*(s.R.K+2) ≤ exp (κ*r.b_x*M)) :
    Response s r γ (V+1+2*Approx.loss C) z := by
  subst M
  let F := s.frame r z.L z.R z.j
  let w := s.window r z.L z.R z.j
  let M := s.depth z.L z.R z.j
  let m := κ*r.b_x*M
  let n := r.b_x*M
  let h := exp (-(r.b_h*M))
  let D := exp (δ*r.b₂/10^6*M)
  let E := exp (8*δ*r.b₂*M)
  let G := T*s.size z*exp (T*m)
  obtain ⟨hm,hs,hA⟩ := Scene.interior hz h₀
  have hg := cost_upper hz hm hs p₀.single he
  have hρ : 0 < F.ρ := pow_pos (exp_pos _) 2
  have hu : w.u ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hr.inner.1.le) hm)⟩
  have hD : 0 ≤ V/D := div_nonneg (zero_le_one.trans hv) (exp_pos _).le
  have he' : E = exp (8000000*(δ*r.b₂/10^6*M)) := by unfold E; congr 1; ring
  have hh : Boundary.Room w B (exp m) D E M := by
    rw [he']
    exact a.room p₀.growth rfl
  intro t ht b hb
  have hb' : b ∈ Icc (exp (-m)) (exp m) :=
    ⟨(exp_le_exp.mpr (neg_le_neg a.width)).trans hb.1,hb.2.trans (exp_le_exp.mpr a.width)⟩
  obtain ⟨hS₀,hS₁⟩ := h₂ b hb'
  have hl : Local F w M D E B K J₀ m n h G (V/D) t b :=
    ⟨p₀.constant,hρ,hA,p₀.kernel,p₀.size,p₀.step,p₀.shift,ht,hb,one_le_two.trans a.deep,
      fun j hj => by
        have hw : m = κ*j.n := by rw [hj]; unfold m n; ring
        rw [hw]
        exact p₀.price j,
      a.small.1,a.small.2,hh,a.shell hu rfl,a.slope hk,h₁,hD,hg.1,hS₁⟩
  obtain ⟨ha,hp⟩ := p₀.approximation m (one_le_two.trans (a.deep.trans a.width)) G hg
  have hx := (hl.exchange hS₀ ha hp a.narrow p₀.bound p₀.form).trans
    (a.upper p₀.constant.price.1 p₀.step p₀.size p₀.bound hv hg p₀.growth)
  dsimp only [discrepancy]
  rw [h₃ t ht b hb]
  exact hx

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

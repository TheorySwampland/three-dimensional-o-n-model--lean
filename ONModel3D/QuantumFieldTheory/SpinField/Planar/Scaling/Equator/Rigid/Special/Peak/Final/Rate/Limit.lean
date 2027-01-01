module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The unnormalised amplitude can be absorbed by the
single-hole estimate at the expense of one extra power of
the outer control. No lower bound on the amplitude is used. -/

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

theorem late (s : Scene hν hS hp) {P : ℝ → Prop} (h : ∀ᶠ M : ℝ in atTop, P M) :
    s.Late (fun z => P (s.depth z.L z.R z.j)) := by
  obtain ⟨N,hh⟩ := eventually_atTop.1 h
  exact (Scene.Late.deep s N).mono fun _ _ hn => hh _ hn

theorem size_upper {z : Sample} (hz : s.Valid z) (hm : 0 ≤ s.depth z.L z.R z.j) :
    s.size z ≤ s.R.K+2 := by
  have hh := Selection.Speed.exponential_le hz.1.1.le s.signal.nonneg s.signal.bound z.j
  have he : Selection.Speed.error s.initial.A.β z.j ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hb : boundary z.ν z.L z.R z.j ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.1.1.le)
      (hm.trans (min_le_right ..)))
  unfold Scene.size Peak.amplitude sigma
  linarith only [hh,he,hb]

theorem cost_upper {z : Sample} (hz : s.Valid z) (hm : 0 ≤ s.depth z.L z.R z.j)
    (hs : 0 ≤ s.size z) (ht : 1 ≤ T) (he : T*(s.R.K+2) ≤ exp m) :
    T*s.size z*exp (T*m) ∈ Icc (0:ℝ) (exp ((T+1)*m)) := by
  have hp := zero_le_one.trans ht
  refine ⟨by positivity,?_⟩
  rw [add_mul,one_mul,exp_add,mul_comm (exp (T*m))]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (size_upper hz hm) hp).trans he)
    (exp_pos _).le

def Gate (s : Scene hν hS hp) (r : Rates) (z : Sample) :=
  let M := s.depth z.L z.R z.j
  ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (exp (-(r.b_x*M))) (exp (r.b_x*M)),
    s.diff r z.L z.R z.j t a =
      ungated (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) t a (r.b_x*M)
        (exp (-(r.b_h*M)))

theorem Safety.gate (a : Safety L T J κ δ δ₀ δ₁ d) (hr : s.Room r d C₀)
    (hc : 1 ≤ C₀) : s.Late (Gate s r) := by
  have hd := a.distance hr (le_refl r.b_x)
  have h := raw_gate ((zero_lt_one.trans_le hc).trans_le hr.factor) hr.inner.1 hr.annulus.1 hd
  exact (late s h).mono fun z _ hh t ht b hb =>
    hh _ _ _ _ _ _ _ ht.2 hb.1

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

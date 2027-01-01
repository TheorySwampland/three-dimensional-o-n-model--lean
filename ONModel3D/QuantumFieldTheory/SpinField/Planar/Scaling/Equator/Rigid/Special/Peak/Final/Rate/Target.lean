module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Supply the separated and one-hole estimates on
the same annulus as the two physical variation estimates. -/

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

def SingleAt (s : Scene hν hS hp) (r : Rates) (T κ : ℝ) (z : Sample) :=
  let M := s.depth z.L z.R z.j
  let F := s.frame r z.L z.R z.j
  let w := s.window r z.L z.R z.j
  let m := κ*r.b_x*M
  let G := T*s.size z*exp (T*m)
  ∀ a ∈ Icc (exp (-m)) (exp m), Band.SingleControl F w a m G ∧ Final.Boundary.Separated F w a m G

theorem single_at {N η : ℝ} (hη : 0 < η)
    (he : Single.Estimate s r T (κ*r.b_x) N η)
    (ho : Single.Outer s r T (κ*r.b_x) N η) :
    s.Late (SingleAt s r T κ) := by
  refine ⟨N,η,hη,fun z hz hd hn => ?_⟩
  have h := he z hz hd hn
  have g := ho z hz hd hn
  dsimp only at h g
  simp only [mul_assoc] at h g
  intro a ha
  simp only [mul_assoc] at ha
  constructor
  · unfold Band.SingleControl
    simp only [mul_assoc]
    exact fun t ht => h t ht a ha
  · unfold Final.Boundary.Separated
    simp only [mul_assoc]
    exact fun t ht => g t ht a ha

def WardAt (s : Scene hν hS hp) (r : Rates) (B V δ : ℝ) (z : Sample) :=
  let M := s.depth z.L z.R z.j
  let D := exp (δ*r.b₂/10^6*M)
  let E := exp (8*δ*r.b₂*M)
  Variation.Estimate (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) (B^2) D E M (V/D)

structure Parameters (ν : Construction.Mesh.Grid.Law) (B J₀ K C L T J κ : ℝ) : Prop where
  constant : Optics.Constants ν B
  kernel : Controlled K
  size : 1 ≤ K
  step : 1 ≤ J₀
  shift : ∀ u ∈ Icc (0:ℝ) 1, |deriv smoothTransition u| ≤ J₀
  bound : 1 ≤ C
  form : UniformForm C
  price : ∀ p : Band.Chart, p.Price (exp (κ*p.n))
  order : 1 ≤ κ
  growth : Growth B J₀ K L
  base : 1 ≤ L
  single : 1 ≤ T
  geometric : 1 ≤ J
  approximation : ∀ m ≥ (1:ℝ), ∀ G ∈ Icc (0:ℝ) (exp ((T+1)*m)),
      exp m ≤ exp (J*m) ∧ Band.price B G (exp m) ≤ exp (J*m)

theorem parameters (hb : Optics.Constants ν B) (ht : 1 ≤ T) :
    ∃ J₀ K C L J κ, Parameters ν B J₀ K C L T J κ := by
  obtain ⟨K,hk,h⟩ := Boundary.controlled
  obtain ⟨J₀,hj,g⟩ := Boundary.transition
  obtain ⟨C,hc,f⟩ := Source.Motion.uniform_form
  obtain ⟨L,hl,u⟩ := growth hb.price.1 hj hk
  obtain ⟨κ,hw,w⟩ := ((eventually_ge_atTop (1:ℝ)).and Band.eventual).exists
  obtain ⟨J,ha,v⟩ := Band.allowance hb.price.1
    (show 1 ≤ T+1 from ht.trans (le_add_of_nonneg_right zero_le_one))
  exact ⟨J₀,K,C,L,J,κ,hb,h,hk,hj,g,hc,f,w,hw,u,hl,ht,ha,v⟩

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

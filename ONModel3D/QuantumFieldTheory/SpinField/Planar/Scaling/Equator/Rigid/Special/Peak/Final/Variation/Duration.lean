module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Coefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deep observations have large physical depth, bounded scalar amplitude and
a simultaneous calibration of both apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Transport
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Source.Expansion (counter counter_nonneg)
open Peak (Sample)
variable {s : Scene hν hS hp} {r : Rates} {δ δ₀ C₀ m ε B C A K U D X : ℝ}
    {n : ℕ} {z : Sample}

open Selection.Speed (exponential_le error_le_one)

theorem time (h : s.Valid z) : s.depth z.L z.R z.j ≤ z.j := by
  unfold Scene.depth Peak.Curvature.scale
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (sub_le_self _ h.2.1))

theorem amplitude (h : s.Valid z) (hm : 0 ≤ s.depth z.L z.R z.j) :
    s.size z ≤ s.R.K + (1+1) := by
  unfold Scene.depth Peak.Curvature.scale at hm
  have hu := le_min_iff.mp (le_min_iff.mp hm).2
  exact add_le_add (exponential_le h.1.1.le s.signal.nonneg s.signal.bound _)
    (add_le_add (error_le_one (Nat.cast_nonneg z.j) _)
      (Peak.boundary_le_one h.1.1.le (sub_nonneg.mp hu.1) (sub_nonneg.mp hu.2)))

theorem duration (s : Scene hν hS hp) {Q : ℝ → Prop} (hq : ∀ᶠ m in atTop, Q m) :
    s.Deep fun z => Q (s.depth z.L z.R z.j) := by
  apply s.deep
  intro z hz ht _
  exact (Peak.Curvature.tendsto_atStep hz ht).eventually hq

theorem calibration (s : Scene hν hS hp) (r : Rates) :
    ∃ U > (0:ℝ), s.Deep fun z =>
      0 ≤ s.depth z.L z.R z.j →
      |(s.frame r z.L z.R z.j).correction 1 0 0| ≤ U * s.size z := by
  obtain ⟨U,hU,η,hη,N,h⟩ := s.coefficients one_pos
  refine ⟨U,hU,η,hη,N,fun z hz hd hv hm => ?_⟩
  have he := h z hz hd hv r 0 (by rw [abs_zero]; exact div_nonneg hm two_pos.le)
  rw [abs_zero,mul_zero,exp_zero,mul_one] at he
  exact he

structure Margin (s : Scene hν hS hp) (r : Rates) (δ B A C U : ℝ) (n : ℕ)
    (P : Pricing ν (enlarged B)) (T : Rate ν) (m : ℝ) : Prop where
  length : 6 ≤ m
  bound : 2000 ≤ exp (epsilon r δ*m)
  base : B ≤ exp (epsilon r δ*m)
  optical : A ≤ exp (epsilon r δ*m)
  order : ((n+1 : ℕ):ℝ) ≤ exp m
  volume : C ≤ exp m
  point : P.L ≤ exp m
  scalar : P.A ≤ exp m
  signal : s.R.K + (1+1) ≤ exp m
  charge : 64^4*s.initial.g.cost ≤ exp m
  counter : Source.Expansion.counter T s.initial.g.cost U ≤ exp m
  fine : (P.size:ℝ) ≤ exp (m/2)
  room : P.U ≤ exp (r.b*m)
  small : 8 ≤ exp (r.b₂*m)

theorem margin (s : Scene hν hS hp) (h : Width r δ) (B A C U : ℝ) (n : ℕ)
    (P : Pricing ν (enlarged B)) (T : Rate ν) :
    ∀ᶠ m in atTop, Margin s r δ B A C U n P T m := by
  have ht {a : ℝ} (ha : 0 < a) : Tendsto (fun m => exp (a*m)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  have hd := ht h.epsilon.1
  have hv : Tendsto (fun m => exp (m/2)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)
  filter_upwards [eventually_ge_atTop (6:ℝ),hd.eventually_ge_atTop 2000,
    hd.eventually_ge_atTop B,hd.eventually_ge_atTop A,tendsto_exp_atTop.eventually_ge_atTop
      ((n+1 : ℕ):ℝ),tendsto_exp_atTop.eventually_ge_atTop C,
    tendsto_exp_atTop.eventually_ge_atTop P.L,tendsto_exp_atTop.eventually_ge_atTop P.A,
    tendsto_exp_atTop.eventually_ge_atTop (s.R.K+(1+1)),
    tendsto_exp_atTop.eventually_ge_atTop (64^4*s.initial.g.cost),
    tendsto_exp_atTop.eventually_ge_atTop (counter T s.initial.g.cost U),
    hv.eventually_ge_atTop P.size,(ht h.first.1).eventually_ge_atTop P.U,
    (ht h.inner.1).eventually_ge_atTop 8] with m a b c d e f g i j l o p q u
  exact ⟨a,b,c,d,e,f,g,i,j,l,o,p,q,u⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end

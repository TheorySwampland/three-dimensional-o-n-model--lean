module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Assemble the real visit conditions on a common late tail of the chart parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

open Peak (Sample)
variable {s₀ : Scene hν hS hp} {r : Rates} {z : Sample} {γ δ C₀ : ℝ}

theorem range_late (s₀ : Scene hν hS hp) (hx : 0 < r.b_x) (hγ : 0 < γ) (T : ℝ) :
    s₀.Late fun z =>
      let M := s₀.depth z.L z.R z.j
      100 ≤ r.b_x*M ∧ T ≤ 2*(γ*M) := by
  have hi : Tendsto (fun M : ℝ => M) atTop atTop := tendsto_id
  exact Seam.eventual_depth s₀ (((hi.const_mul_atTop hx).eventually_ge_atTop _).and
    (((hi.const_mul_atTop hγ).const_mul_atTop two_pos).eventually_ge_atTop _))

theorem window {M : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (r.b_x/10000)) (hM : 0 ≤ M) :
    2*(γ*M) ∈ Icc (0:ℝ) (r.b_x*M/1000) := by
  have he := mul_le_mul_of_nonneg_right hγ.2 hM
  have ht := mul_nonneg hγ.1.le hM
  constructor <;> linarith only [he,ht]

theorem scene_price {β J U δ T : ℝ} {k : ℕ}
    (h : Reading s₀ r γ K H z) (hh : Order δ β C J k)
    (ht : ∀ t ≥ T, level δ C J U k t) (hT : 0 ≤ T)
    (hγ : γ ∈ Ioc (0:ℝ) (r.b_x/10000))
    (hk : 1 ≤ K) (hu : 1 ≤ U) (hH : 1 ≤ H) :
    let M := s₀.depth z.L z.R z.j
    let F := s₀.frame r z.L z.R z.j
    let w := s₀.window r z.L z.R z.j
    let m := r.b_x*M
    let X := 2*(γ*M)
    100 ≤ m → T ≤ X →
    Origin F w m (C*s₀.size z) →
    (∀ σ ∈ Icc (exp (-X)) 1, ∀ L ∈ Icc 1 (exp (m/4)), σ*L^2 ≤ 1/C →
      ∀ v ∈ Icc 0 (σ*L^2), ∀ y : Point 2, ‖y‖ ∈ Icc (exp (-(9/10*m))) L →
        |raw F w v σ y - raw F w 0 0 y| ≤ C*s₀.size z*σ^(15/16:ℝ)*L^β*‖y‖^(-(4:ℝ))) →
    (∀ σ ∈ Icc (exp (-X)) 1, ∀ L ∈ Icc 1 (exp (m/4)), σ*L^2 ≤ 1/U →
      ∀ y : Point 2, ‖y‖ ∈ Icc L (exp m) →
      ∀ v ∈ Icc 0 (log (D σ y)), |Seam.k F w v σ y| ≤
        U*s₀.size z*L^(-(k:ℝ))*σ^(-J)*(1+‖y‖)^(-(4:ℝ))) →
    Seam.Priced (price T (bill K (C+1+2*H)) (rough K H (exp (-T)))*s₀.size z) X
      (Seam.B F w m 0) := by
  intro M F w m X hm hx ho hv hs
  have hi : Input F w m X (s₀.size z) β C J K H U k :=
    ⟨hm,window hγ h.1,h.2.1,hk,hH,hu,h.2.2.2.1,h.2.2.2.2,ho,hv,hs⟩
  exact hi.fit hh hT ht hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end

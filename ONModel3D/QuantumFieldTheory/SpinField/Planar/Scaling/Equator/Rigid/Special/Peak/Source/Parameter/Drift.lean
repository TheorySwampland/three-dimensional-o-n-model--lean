module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Parameter.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the finite list of test bounds to all allowed units
at once, absorbing the unit change into the magnetic size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Parameter

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (smooth_deriv codim bump)
open Equator.Quiet.Profile.Insertion (Frame)
open Peak (Sample)
open Peak.Curvature
open scoped Topology ContDiff

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
variable {F : Frame} {a M C η t o q p' B : ℝ} {j m : ℕ}

def Stable (s : Scene hν hS hp) (r : Rates) (p' η C : ℝ) (m : ℕ) (z : Sample) :=
  let M := s.depth z.L z.R z.j
  let F := s.frame r z.L z.R z.j
  ∀ B > (0:ℝ), |log B| ≤ M/8 →
    DriftBound (Unit.frame F B) (Unit.total (s.size z) B p') (M/2) C η m

theorem drift (s : Scene hν hS hp) (r : Rates) (m : ℕ) {η p' : ℝ}
    (he : 0 < η) (hp' : 0 < p') :
    ∃ C ≥ (1:ℝ), s.Deep fun z =>
      let M := s.depth z.L z.R z.j
      let F := s.frame r z.L z.R z.j
      ∀ B > (0:ℝ), |log B| ≤ M/8 →
        DriftBound (Unit.frame F B) (Unit.total (s.size z) B p') (M/2) C η m := by
  change ∃ C ≥ (1:ℝ), s.Deep (Stable s r p' η C m)
  induction m with
  | zero =>
    refine ⟨1,le_rfl,1,one_pos,0,?_⟩
    intro z _ _ _ B _ _ t _ j hj hj'
    exact (hj.not_ge hj').elim
  | succ m ih =>
    let q := min (2*p') η
    have hq : 0 < q := lt_min (by positivity) he
    obtain ⟨C,hC,δ,hδ,N,ha⟩ := shifted s hq m
    obtain ⟨D,hD,ε,hε,L,hb⟩ := ih
    refine ⟨max D (C*exp q),hD.trans (le_max_left ..),min ε δ,lt_min hε hδ,max L N,?_⟩
    intro z hz hn hv B hB hlog t ht j hj hj'
    rcases lt_or_eq_of_le hj' with hl|rfl
    · have hh := hb z hz ((le_max_left ..).trans hn) (hv.trans (min_le_left ..)) B hB hlog t ht j hj
        (Nat.le_of_lt_succ hl)
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le)
    obtain ⟨hs,hs'⟩ := ha z hz ((le_max_right ..).trans hn) (hv.trans (min_le_right ..))
    have ht' : |log B+t| ≤ s.depth z.L z.R z.j/2 := by
      linarith only [abs_add_le (log B) t,hlog,ht,abs_nonneg t]
    rw [gap_iterate (F := Unit.frame (s.frame r z.L z.R z.j) B) hν]
    change |(Unit.total (s.size z) B p')⁻¹ *
      (Equator.Quiet.Profile.smooth ν (deriv (deriv (iteratedDeriv m bump))) ((z.j:ℝ)+log B+t)/2)| ≤ _
    rw [add_assoc]
    exact (convert_bound hs hC hq (min_le_left ..) (min_le_right ..) (hs' _ ht')).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Parameter
end

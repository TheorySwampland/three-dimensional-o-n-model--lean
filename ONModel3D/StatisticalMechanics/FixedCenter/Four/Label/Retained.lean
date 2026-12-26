module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Resampled
import Mathlib.Tactic

/-! A retained column contributes one likelihood factor besides the cutoff.
Its other real component and terminal count are bounded by the old label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}
variable [DecidableEq E] {i : Index E} {rev : Bool} {j : Fin m}
  {M : World N V E m → ℝ} {H : Snapshot N V E → ℝ}
variable [Fintype E] [Fintype V]

variable {u : Clip.Column m}

omit [Fintype V] in
theorem retained (hi : i.1.1.1 ∉ I) (hR : 0 < R)
    (hp : prob C K R n (setColumn x i u) I ≠ 0) :
    ‖x.1.2 (i.1.1.1,true)‖ ≤ C ∧ (Arrow.total n i.1.1 : ℝ) ≤ K ∧
      ∀ l : Fin 2, ((i.1.1,true),l) ≠ i → Mesh.maximum x.2 ((i.1.1,true),l) ≤ R := by
  refine ⟨keep_of_prob hp _ hi true,count_of_prob hp hi,fun l hl => ?_⟩
  have h := path_of_prob (i := ((i.1.1,true),l)) hR hp hi
  simpa only [setColumn,Clip.maximum_splice_other _ hl] using h.le

variable [DecidableEq V]

theorem local_retained (G : Graph N V E) (t : E → ℝ) (n : Flow (Side E))
    (x y : World N V E m) (hi : i.1.1.1 ∉ I) (a : Test rev j i C R A M H)
    (hR : 0 < R)
    (hl : ∀ u, prob C K R n (setColumn x i u) I ≠ 0 →
      Control rev j R (Likelihood.L C K) (fun w => Likelihood.mass G Δ t n (setColumn x i w))) :
    Clip.Local rev j i R (Likelihood.L C K) A
      (fun W => density G Δ C K R t n I (x.1,W) y)
      (fun W => M (Fill.replaceWorld G I (x.1,W) y))
      (fun W => H (now (Fill.replaceWorld G I (x.1,W) y) (Innovation.node rev j))) x.2 := by
  by_cases hz : ∀ w, density G Δ C K R t n I (setColumn x i w) y = 0
  · exact Clip.Local.zero hz
  obtain ⟨u,hu⟩ := not_forall.mp hz
  have hs := good_of_density hR hu
  rw [replace_old G x y hi] at hs
  have hc := (hl u (prob_ne_zero hu)).mul_const
    (mul_nonneg (prob_nonneg C K R n (setColumn x i 0) I)
      (Fill.worldWeight_nonneg G Δ C R I y))
  exact a.local_of (S := fun W => Fill.replaceWorld G I (x.1,W) y)
    (D := fun W => density G Δ C K R t n I (x.1,W) y) (W := x.2)
    hs hc (replace_old G x y hi) (density_old G Δ C K t n x y hi hR)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end

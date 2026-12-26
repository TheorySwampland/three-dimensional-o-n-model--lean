module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Factor
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Section
import Mathlib.Tactic

/-! On a marked edge the new column has only the cutoff as a density
factor. This argument imposes no time horizon or count restriction. -/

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

theorem density_old (G : Graph N V E) (Δ C K : ℝ) (t : E → ℝ) (n : Flow (Side E))
    (x y : World N V E m) (hi : i.1.1.1 ∉ I) (hR : 0 < R) (w : Clip.Column m) :
    density G Δ C K R t n I (setColumn x i w) y =
      Clip.χ R w () * (Likelihood.mass G Δ t n (setColumn x i w) *
        (prob C K R n (setColumn x i 0) I * Fill.worldWeight G Δ C R I y)) := by
  rw [density,prob_setColumn hR _ _ _ _ hi]
  ring

theorem density_new (G : Graph N V E) (Δ C K : ℝ) (t : E → ℝ) (n : Flow (Side E))
    (x y : World N V E m) (hi : i.1.1.1 ∈ I) (hR : 0 < R) (w : Clip.Column m) :
    density G Δ C K R t n I x (setColumn y i w) =
      Clip.χ R w () * density G Δ C K R t n I x (setColumn y i 0) := by
  rw [density,density,fill_setColumn G hR _ _ _ hi,mul_left_comm]

variable [DecidableEq V]

theorem local_marked (G : Graph N V E) (t : E → ℝ) (n : Flow (Side E))
    (x y : World N V E m) (hi : i.1.1.1 ∈ I) (a : Test rev j i C R A M H)
    (hΔ : 0 < Δ) (hR : 0 < R) :
    Clip.Local rev j i R (Likelihood.L C K) A
      (fun W => density G Δ C K R t n I x (y.1,W))
      (fun W => M (Fill.replaceWorld G I x (y.1,W)))
      (fun W => H (now (Fill.replaceWorld G I x (y.1,W)) (Innovation.node rev j))) y.2 := by
  by_cases hz : ∀ w, density G Δ C K R t n I x (setColumn y i w) = 0
  · exact Clip.Local.zero hz
  obtain ⟨u,hu⟩ := not_forall.mp hz
  have hs := good_of_density hR hu
  rw [replace_new G x y hi] at hs
  have hc := Control.const (rev := rev) (j := j) (R := R)
    (density_nonneg G hΔ C K R t n I x (setColumn y i 0)) (Likelihood.L_nonneg C K)
  exact a.local_of (S := fun W => Fill.replaceWorld G I x (y.1,W))
    (D := fun W => density G Δ C K R t n I x (y.1,W)) (W := y.2)
    hs hc (replace_new G x y hi) (density_new G Δ C K t n x y hi hR)

theorem local_new (G : Graph N V E) (t : E → ℝ) (n : Flow (Side E))
    (x y : World N V E m) (hi : i.1.1.1 ∈ I) (a : Test rev j i C R A M H)
    (hΔ : 0 < Δ) (_hm : (m:ℝ)*Δ ≤ b) (_hb : b ≤ 1) (hR : 0 < R)
    (_hsmall : b*C + 2*R ≤ 1/2) (_hexp : Real.exp (Likelihood.L C K * (2*R)) ≤ 2) :
    Clip.Local rev j i R (Likelihood.L C K) A
      (fun W => density G Δ C K R t n I x (y.1,W))
      (fun W => M (Fill.replaceWorld G I x (y.1,W)))
      (fun W => H (now (Fill.replaceWorld G I x (y.1,W)) (Innovation.node rev j))) y.2 :=
  local_marked G t n x y hi a hΔ hR

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every small window in a fixed neighborhood is estimated by
the outermost quarter norm, with one factor for shrinking and no
dependence on the operator norm of the preparation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir

open Critical Set Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Refined.Blend (Growth)
open Cap.Pass (coefficient)
open Section (charge)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {U : Motion H} {Y : H →L[ℂ] H}
    {K : Submodule ℂ H} {B : VonNeumannAlgebra H} {p : ℂ}
    {A R s q l : ℝ} {N S T : Set ℂ} {n : ℕ}

structure Charts (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (U : Motion H)
    (K : Submodule ℂ H) (q : ℝ) : Prop where
  seamless : Seamless M
  vacuum : ‖Ω‖ = 1
  fixed : U Ω = Ω
  motion : ∀ E, conjugate U (M E) = M E
  lower : 1 < q
  all : ∀ p : ℂ, ∀ R : ℝ, 0 < R → ∃ (Q : FieldLaw 2) (c Δ : ℝ)
    (k : Keeps Q Level.Even.Sign.antipode) (d : Scalar.Law Q c Δ)
    (S : Set H), K = Scalar.generated S ∧ Nonempty (Scalar.Path M Ω U S d k p R q)

variable [TopologicalSpace.SeparableSpace H]

theorem Charts.bound (f : Charts M Ω U K q)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hb : conjugate U B = B)
    (hl : 0 < l) (hi : M (ball p l) ≤ B)
    (hA : 0 ≤ A) (h : Dyadic.Small n s R N S T) (hs : 0 < s) (hs' : 100*s ≤ l)
    (hp : ∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s)
    (g : Growth (M (ball p (100*s))) Ω (M N) (M T) (M S) (Piece.amount A s) 30)
    (hy : Y ∈ B.commutant) (hx : ‖Y Ω‖ = 1) (hz : star Y (Y Ω) ∈ K) :
    |charge M (Y Ω) Ω N S T| ≤ coefficient A s *
      (‖Gap.average u v U Y‖ * ((100/l)*s)^q) := by
  obtain ⟨_,_,_,_,_,_,hk,⟨b⟩⟩ := f.all p l hl
  have ht : 100/l*s ∈ Ioc (0:ℝ) 1 := by
    rw [div_mul_eq_mul_div]
    exact ⟨by positivity,(div_le_one hl).mpr hs'⟩
  have he : 100/l*s*l = 100*s := by rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hl.ne']
  obtain ⟨r,_⟩ := b.shared _ ht
  rw [he] at r
  obtain ⟨w,hw,hh⟩ := Pass.pair f.seamless f.vacuum f.fixed f.motion hA h hs hp g r.cyclic r.dual
  have hu := Pass.shrink b f.seamless f.vacuum f.fixed f.motion ht hl (anti hi hy) hx
    (hk ▸ hz) (by rw [he]; exact r.cyclic) (by rw [he]; exact r.dual)
  have hv := Pass.average_le hi b.base.cyclic b.base.dual u v hy (f.motion _) hb
  have hu' : ‖Gap.average r.cyclic r.dual U Y‖ ≤ ‖Gap.average b.base.cyclic b.base.dual U Y‖ * (100/l*s)^q := by
    refine le_trans (le_of_eq ?_) hu
    have aux : ∀ a a' : ℝ, a = a' → ∀ (u : Cyclic (M (ball p a)) Ω)
        (v : Cyclic (M (ball p a)).commutant Ω)
        (u' : Cyclic (M (ball p a')) Ω) (v' : Cyclic (M (ball p a')).commutant Ω),
        ‖Gap.average u v U Y‖ = ‖Gap.average u' v' U Y‖ := by
      rintro a _ rfl _ _ _ _
      rfl
    exact aux _ _ he.symm _ _ _ _
  have hn := (f.seamless.planar.isotone (ball_subset_ball hs')).trans hi
  rw [hh _ (anti hn hy) hx]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul hw (hu'.trans (mul_le_mul_of_nonneg_right hv (by positivity)))
      (norm_nonneg _) (Pass.positive hA _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir

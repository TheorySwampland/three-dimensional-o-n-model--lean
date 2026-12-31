module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Tangent
import Mathlib.Tactic

/-! The chain comparison after averaging the spins. The only signed
coefficient is multiplied by an absolutely convergent positive series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness
open Mark (vectors integrable_prior continuous_vectors)
open LeeYang (prior)

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

variable {N : ℕ+} {a b : Fin N} {R : (V → SpinSpace N) → ℝ}

omit [DecidableEq V] in
theorem integrate {F : ℕ → (V → Spin N) → ℝ} {G A : (V → Spin N) → ℝ}
    (hF : ∀ k, Continuous (F k)) (hG : Continuous G) (hA : Continuous A)
    (hn : ∀ k σ, 0 ≤ F k σ) (hs : ∀ σ, HasSum (fun k => F k σ) (G σ)) :
    HasSum (fun k => ∫ σ, F k σ * A σ ∂prior V N) (∫ σ, G σ * A σ ∂prior V N) := by
  refine hasSum_integral_of_dominated_convergence (fun k σ => F k σ * |A σ|)
    (fun k => ((hF k).mul hA).aestronglyMeasurable)
    (fun k => .of_forall fun σ => by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn k σ)])
    (.of_forall fun σ => ((hs σ).mul_right |A σ|).summable) ?_
    (.of_forall fun σ => (hs σ).mul_right (A σ))
  simp only [fun σ => ((hs σ).mul_right |A σ|).tsum_eq]
  exact integrable_prior (hG.mul hA.abs)

def read (a : Fin N) (σ : V → Spin N) : V → ℝ := pick a (vectors σ)

omit [DecidableEq V] in
theorem continuous_read (a : Fin N) : Continuous (read (V := V) a) :=
  (smooth_pick _).continuous.comp continuous_vectors

omit [DecidableEq V] in
theorem integral_product {F G : (V → Spin N) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Integrable (fun σ => F σ * G σ) (prior V N) := integrable_prior (hF.mul hG)

theorem comparison (hs : ∀ i j, J i j = J j i) (hJ : ∀ i j, 0 ≤ J i j)
    (hN : 2 ≤ N.val) (hab : b ≠ a) (hR : ContDiff ℝ 1 R) (hr : fixed a R)
    (he : swapped a b R) (hp : ∀ σ, 0 ≤ R (vectors σ)) (s : Finset V) (h t : ℝ) :
    (∫ σ, Sign.mass J (fun _ => h) (read a σ) *
      (Real.exp (t * (square s (read a σ) + square s (read b σ) - diagonal J h s (read a σ))) *
        (Wick.partition J (read b σ) * R (vectors σ))) ∂prior V N) ≤
    ∫ σ, Sign.mass J (fun _ => h) (read a σ) * (tilt J s t (read b σ) * R (vectors σ))
      ∂prior V N := by
  let X := read (V := V) a
  let Y := read (V := V) b
  let r := fun σ => R (vectors σ)
  let W := Wick.partition J
  let H := Sign.mass J (fun _ => h)
  let U := fun σ => common J h s t (X σ) (Y σ) (r σ)
  let A := fun σ => U σ * (1 + t * (diagonal J h s (X σ) - square s (X σ)))
  let B := fun σ => U σ * t
  let C := fun σ => tilt J s t (Y σ) * r σ
  let L (k : ℕ) := fun σ => chain J h k W (X σ)
  let T (k : ℕ) := fun σ => trace J s (chain J h k W) (X σ)
  have cX : Continuous X := continuous_read _
  have cY : Continuous Y := continuous_read _
  have cr : Continuous r := hR.continuous.comp continuous_vectors
  have cW : Continuous W := Wick.continuous_partition
  have cH : Continuous H := Sign.continuous_mass
  have cS := (smooth_square s).continuous
  have cD : Continuous (diagonal J h s) := continuous_diagonal _
  have cU : Continuous U := by
    unfold U common
    exact (continuous_const.mul (continuous_const.mul
      (((cS.comp cX).add (cS.comp cY)).sub (cD.comp cX))).rexp).mul ((cW.comp cY).mul cr)
  have cA : Continuous A := cU.mul (continuous_const.add
    (continuous_const.mul ((cD.comp cX).sub (cS.comp cX))))
  have cB : Continuous B := cU.mul continuous_const
  have cC : Continuous C := ((smooth_tilt _ _).continuous.comp cY).mul cr
  have cL (k) : Continuous (L k) := (continuous_chain k cW).comp cX
  have cT (k) : Continuous (T k) := (continuous_trace s (continuous_chain k cW)).comp cX
  have h₁ (k) : (∫ σ, L k σ * A σ ∂prior V N) + (∫ σ, T k σ * B σ ∂prior V N) ≤
      2 * ∫ σ, L k σ * C σ ∂prior V N := by
    have hq := exchange (f := tilt J s t) (g := W) J h k hN hab (smooth_tilt s t)
      smooth_partition hR hr he
    have cq : Continuous fun σ => chain J h k (tilt J s t) (X σ) * (W (Y σ) * r σ) :=
      ((continuous_chain _ (smooth_tilt _ _).continuous).comp cX).mul ((cW.comp cY).mul cr)
    have hl := integral_product (cL k) cA
    have ht := integral_product (cT k) cB
    have hw := integral_product (cL k) cC
    change (∫ σ, chain J h k (tilt J s t) (X σ) * (W (Y σ) * r σ) ∂prior V N) =
      ∫ σ, L k σ * C σ ∂prior V N at hq
    rw [two_mul, ← integral_add hl ht]
    refine le_trans ?_ (add_le_add hq.le le_rfl)
    rw [← integral_add (integrable_prior cq) hw]
    exact integral_mono (hl.add ht) ((integrable_prior cq).add hw) fun σ =>
      point hs hJ s h t k (X σ) (Y σ) (hp σ)
  have hL (k σ) : 0 ≤ L k σ := coefficient_pos hJ h k _
  have hT (k σ) : 0 ≤ T k σ := trace_nonneg hJ s (coefficient_pos hJ h k) _
  have sL (σ) : HasSum (fun k => L k σ) (H (X σ)) := chain_sum hs h _
  have sT (σ) : HasSum (fun k => T k σ) (trace J s H (X σ)) := trace_sum hs hJ s h _
  have hu := hasSum_le h₁ ((integrate cL (cH.comp cX) cA hL sL).add
    (integrate cT ((continuous_trace s cH).comp cX) cB hT sT))
    ((integrate cL (cH.comp cX) cC hL sL).mul_left 2)
  refine le_of_mul_le_mul_left (le_trans ?_ hu) (by norm_num)
  rw [← integral_add (integral_product (cH.comp cX) cA)
    (integral_product ((continuous_trace (J := J) s cH).comp cX) cB), ← integral_const_mul]
  exact (integral_congr_ae (.of_forall fun σ => by
    dsimp only [A,B,U,common,H,X,Y,r,Function.comp_apply,Pi.add_apply]
    rw [trace_mass hs]
    unfold diagonal
    ring)).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end

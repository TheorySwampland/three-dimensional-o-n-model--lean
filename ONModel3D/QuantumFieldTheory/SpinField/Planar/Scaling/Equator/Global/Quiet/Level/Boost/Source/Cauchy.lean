module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Departure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Closed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At each proper intermediate node the product can still be
translated beyond that node. A bound at the farther edge makes
the translated vectors Cauchy by the three lines estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {α β δ a b : ℝ} {n i : ℕ}

local notation "S₀" => standard h h'
local notation "J₀" => modularConjugation S₀
local notation "U₀" => (fun t => LinearIsometryEquiv.toLinearIsometry (unitary S₀ t))

variable {U : ℝ → H →ₗᵢ[ℂ] H} {τ σ : ℝ}

omit [CompleteSpace H] in
theorem intermediate {X Y Z : ℕ → H} (hU : ∀ x, U 0 x = x)
    (hx : CauchySeq X) (hr : ∀ k, Reach (fun t => U t) (X k) (Y k) τ)
    (hy : ∀ k, ‖Y k‖ ≤ a)
    (hs : ∀ k, Reach (fun t => U t) (X k) (Z k) σ)
    (hσ : 0 < σ) (hτ : σ < τ) : CauchySeq Z := by
  have he : 0 < 1 - σ/τ := sub_pos.mpr ((div_lt_one (hσ.trans hτ)).mpr hτ)
  have hb (k m : ℕ) : dist (Z k) (Z m) ≤ dist (X k) (X m) ^ (1 - σ/τ) * (a+a) ^ (σ/τ) := by
    rw [dist_eq_norm,dist_eq_norm]
    exact Reach.norm_le (hU _) ((hr k).sub (hr m)) ((hs k).sub (hs m)) hσ hτ.le le_rfl
      ((norm_sub_le _ _).trans (add_le_add (hy k) (hy m)))
  have ht := ((cauchySeq_iff_tendsto_dist_atTop_0.mp hx).rpow_const (.inr he.le)).mul_const
    ((a+a) ^ (σ/τ))
  rw [Real.zero_rpow he.ne',zero_mul] at ht
  exact cauchySeq_iff_tendsto_dist_atTop_0.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => hb _ _) ht)

omit [CompleteSpace H] in
theorem compose_limit {A : ℕ → H →L[ℂ] H} {X : ℕ → H} {x y : H}
    (hb : ∀ k, ‖A k‖ ≤ b) (hx : Tendsto X atTop (𝓝 x))
    (ha : Tendsto (fun k => A k x) atTop (𝓝 y)) :
    Tendsto (fun k => A k (X k)) atTop (𝓝 y) := by
  refine ha.congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
    (show Tendsto (fun k => b * ‖X k - x‖) atTop (𝓝 0) by
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul b)
  rw [dist_comm,dist_eq_norm,← map_sub]
  exact (A k).le_of_opNorm_le (hb k) _

variable {V : ℕ → Option ℕ → ℂ → H →L[ℂ] H} {c : Option ℕ → ℝ}
    {X : Option ℕ → H →L[ℂ] H}
    (hΩ : ‖Ω‖ ≤ 1) (hV : ∀ k j, Orbit h h' (V k j))
    (hb : ∀ k j, ‖V k j 0‖ ≤ c j)
    (hX : ∀ j x, Tendsto (fun k => V k j 0 x) atTop (𝓝 (X j x)))

include hV hb

theorem step_reach (hd : 0 < δ) (hi : ((i:ℝ)+1)*δ ≤ π) (k : ℕ) :
    Reach (fun t => unitary S₀ t)
      (V k (some i) 0 (orbitWord (V k) Ω (run δ i))) (orbitWord (V k) Ω (run δ (i+1))) δ := by
  rw [run_next,← orbitWord_cons]
  refine (orbitWords (hV k) (hb k)).reach _ _ hd (launch hd.le (by linarith)) ?_
  rw [← run_next]
  exact run_ordered hd.le (by rwa [Nat.cast_succ])

include hΩ hX

theorem run_cauchy (hd : 0 < δ) (hi : i*δ < π) :
    CauchySeq (fun k => orbitWord (V k) Ω (run δ i)) := by
  induction i with
  | zero =>
    simpa only [run,trail,tag,List.map_nil,List.nil_append,Nat.cast_zero,zero_mul,
      orbitWord,orbitProduct,List.map_singleton,List.prod_singleton,Complex.ofReal_zero,
      zero_add] using (hX none Ω).cauchySeq
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hi
    have he : i*δ ≤ π := by linarith
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (ih (by linarith))
    let l := (0,some i) :: run δ i
    let m := shift (π-i*δ) l
    have hl : Ordered l := launch hd.le he
    have hm : Ordered m := extended hd.le he
    have hr (k) : Reach (fun t => unitary S₀ t)
        (V k (some i) 0 (orbitWord (V k) Ω (run δ i))) (orbitWord (V k) Ω m) (π-i*δ) := by
      rw [← orbitWord_cons]
      exact (orbitWords (hV k) (hb k)).reach l _ (by linarith) hl hm
    exact intermediate (U := U₀) (fun x => by rw [unitary_zero]; rfl)
      (compose_limit (fun k => hb k (some i)) hx (hX _ x)).cauchySeq hr
      (fun k => (orbitWords (hV k) (hb k)).norm_le hΩ _ m rfl hm)
      (step_reach hV hb hd (by linarith)) hd (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Norm

/-! Each pair of outward and inward insertions adds two copies of the
same table. The row bound stays fixed and the scalar weights multiply. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {a : Sheet} {P : Slice s} {d : Fin P.n → ℝ} {b : Fin a.n → ℝ} {C : ℝ}

def price (Δ C : ℝ) {n : ℕ} (d : Fin n → ℝ) := rate Δ C ^ n / ∏ i, d i

theorem Ready.price_pos (hr : Ready Δ C P d) (hC : 1 ≤ C) :
    0 < price Δ C d :=
  div_pos (pow_pos (zero_lt_one.trans_le (rate_one Δ hC)) _)
    (Finset.prod_pos fun i _ => hr.pos i)

private theorem prod_append (u : Fin n → ℝ) (v : Fin m → ℝ) :
    (∏ j, Fin.append u v j) = (∏ i, u i) * (∏ i, v i) := by
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem Budget.iterate (ha : Budget Δ C a b) (hd : 1/2 < Δ)
    (hp : Ready Δ C P d) (m : ℕ) :
    let w := ((P.mirror.push ∘ P.push)^[m]) a
    w.n = P.n * (2*m) + a.n ∧ ∃ c, Budget Δ C w c ∧
      ∏ j, c j = ((∏ j, d j)^2)^m * ∏ i, b i := by
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact ⟨by simp,b,ha,by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.comp_apply]
    obtain ⟨hm,c,hc,he⟩ := ih
    let w := ((P.mirror.push ∘ P.push)^[m]) a
    refine ⟨?_,_,(hc.push hd hp).push hd hp.mirror,?_⟩
    · change P.n + (P.n + w.n) = _
      rw [show w.n = _ from hm]
      ring
    change (∏ j, (Fin.append d (Fin.append d c)) j) = _
    rw [prod_append,prod_append,he,pow_succ]
    ring

theorem orbit (hd : 1/2 < Δ) (hC : 1 ≤ C) (g : Geometry K Δ)
    (he : Estimate K Δ) (hp : Ready Δ C P d) (a : Sheet) :
    ∃ B, ∀ m : ℕ, ‖signed K Δ (((P.mirror.push ∘ P.push)^[m]) a)‖ ≤
      B * (price Δ C d ^ 2)^m := by
  obtain ⟨b,hb⟩ := budget hd hC a
  have hd' : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hp.pos i
  have hb' : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hb.pos i
  refine ⟨max ‖signed K Δ a‖ (price Δ C b),fun m => ?_⟩
  cases m with
  | zero => simpa only [pow_zero,mul_one,Function.iterate_zero_apply] using
      (le_max_left ‖signed K Δ a‖ (price Δ C b))
  | succ m =>
    let w := ((P.mirror.push ∘ P.push)^[m+1]) a
    have hs (i) : radius (w.z i) ≤ 1/2 := by
      have hw : w = P.mirror.push (P.push (((P.mirror.push ∘ P.push)^[m]) a)) :=
        Function.iterate_succ_apply' _ _ _
      exact (show ∀ i, radius (w.z i) ≤ 1/2 from by rw [hw]; exact P.mirror.inside _) i
    obtain ⟨hn,c,hc,hw⟩ := hb.iterate hd hp (m+1)
    have hn' := hc.norm hd hC g he hs
    rw [hw,hn,pow_add (rate Δ C),pow_mul,pow_mul] at hn'
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (sq_nonneg _) _))
    unfold price
    rw [div_pow,div_pow,div_mul_div_comm,mul_comm (∏ i, b i),mul_comm (rate Δ C ^ a.n)]
    exact (le_div_iff₀' (mul_pos (pow_pos (sq_pos_of_pos hd') _) hb')).mpr hn'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exponentiate clipped trace readings at the grid stations.
Divide each letter by its own norm allowance, then put back the
common scalar after the background preparation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert

open Critical Filter MeasureTheory Real UniqueCFT.Modular
open Planar.Recovery.Plane (space)
open NormedSpace (normalize)
open Fan (factors factors_action product_ae stations angle angle_zero cap total rotated budget)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {Q : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H}
    {N : ℕ} {l s k σ : ℝ} {Y : Fin N → Lp ℝ 2 Q.toMeasure}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

def letter (l : ℝ) (Y : Fin N → Lp ℝ 2 Q.toMeasure) (i : Fin N) (w : Field 2) :=
  (exp (π/N * l))⁻¹ * factors l Y i w

theorem action (hN : 0 < N) (l : ℝ) (hY : ∀ i, RayAction M J (Y i)) (i : Fin N) :
    TraceAction M J 1 (letter l Y i) := by
  have ha := (factors_action hN l hY i).smul (exp (π/N * l))⁻¹
  rw [abs_of_pos (inv_pos.mpr (exp_pos _)),inv_mul_cancel₀ (exp_pos _).ne'] at ha
  exact ha

theorem letters (hN : 0 < N) (s l : ℝ) (Y : Fin N → Lp ℝ 2 Q.toMeasure) (w : Field 2) :
    angleProduct (letter l Y) (stations N s) w =
      (exp (π*l))⁻¹ * angleProduct (factors l Y) (stations N s) w := by
  rw [← Fan.price hN s l]
  unfold angleProduct letter Level.cost
  simp only [List.map_ofFn,stations,List.prod_ofFn,Function.comp_apply,Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

theorem masked (hN : 0 < N) (hl : 0 ≤ l) (s : ℝ)
    (hY : ∀ i, RayAction M J (Y i)) {y : Lp ℝ 2 Q.toMeasure}
    (he : MemLp (fun w => exp (y w)) 2 Q.toMeasure)
    (hw : MemLp (fun w => exp (y w + Fan.total (fun i => Fan.cap hl (rotated ht s Y i)) w)) 2 Q.toMeasure) :
    exp (π*l) • Dyson.realize J (mask (action hN l hY) (stations N s) (he.toLp _)) =
      J (expVector hw) := by
  rw [← map_smul]
  refine Dyson.realize_eq J hw ?_
  filter_upwards [Lp.coeFn_smul (exp (π*l)) (mask (action hN l hY) (stations N s) (he.toLp _)),
    mask_ae (action hN l hY) (stations N s) (he.toLp _),he.coeFn_toLp,product_ae ht hl s Y]
    with w ha hb hc hd
  rw [ha,Pi.smul_apply,smul_eq_mul,hb,letters hN,hd,hc,exp_add]
  field_simp

theorem station {b : ℕ → ℝ} {B : ℕ → Field 2 → ℝ} {x y : Lp ℝ 2 Q.toMeasure}
    (hB : ∀ n, TraceAction M J (b n) (B n))
    (hσ : 0 < σ) (hb : ∀ n, Tame Q.toMeasure rate σ (Dyson.reading (hB n)))
    (hx : Tendsto (fun n => Dyson.reading (hB n)) atTop (𝓝 x)) (hv : Dyson.sweep ht x = y)
    (he : MemLp (fun w => exp (y w)) 2 Q.toMeasure) (hy : J (expVector he) ≠ 0)
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω)
    (hg : AngleReach J (standard h h') ht)
    (hN : 0 < N) (hY : ∀ i, RayAction M J (Y i)) (hs : 0 < s) (hs' : s ≤ 1)
    (hl : 0 ≤ l) (hk : 0 < k)
    (hw : MemLp (fun w => exp (y w + Fan.total (fun i => Fan.cap hl (rotated ht s Y i)) w)) 2 Q.toMeasure) :
    let z := J (expVector he)
    ∃ A ∈ M.commutant, ‖A‖ ≤ budget s l k ∧
      ‖‖z‖⁻¹ • J (expVector hw) - A (normalize z)‖ ≤ 2/k := by
  intro z
  have hp : ∀ p ∈ stations N s, p.1 < π := by
    refine List.forall_mem_ofFn_iff.mpr fun i => ?_
    exact max_lt (by linarith only [hs',pi_gt_three]) (Stack.node_lt i.isLt)
  have ho := Fan.ordered hs hs' N
  have hr : Within M (normalize z)
      (exp (π*l) • (‖z‖⁻¹ • Dyson.realize J (mask (action hN l hY) (stations N s) (he.toLp _))))
      (budget s l k) (1/k) := by
    cases N with
    | zero => exact absurd hN (lt_irrefl _)
    | succ n =>
      rw [stations,List.ofFn_succ,angle_zero hs] at ho hp ⊢
      exact source hB hσ hb hx hv he hy (action hN l hY) hΩ hg ho hp
        (by positivity) (exp_pos _) (one_div_pos.mpr hk)
  rw [smul_comm,masked hN hl s hY he hw] at hr
  simpa only [← add_div,one_add_one_eq_two] using hr _ (one_div_pos.mpr hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert
end

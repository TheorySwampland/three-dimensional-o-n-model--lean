module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the same weak sample, the globally priced magnetic graphs bound
the genuine Euclidean density uniformly in the arity and all colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic (sphere)
open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

variable {ε δ : ℝ} {f : SpinTest 2}

open Real (exp)

open Pressure.Convolution.Raw (Priced)
open Letter.Period.Magnetic

omit [Fintype κ] in
theorem leg_price (hr : 0 < r) (hu : r ≤ 1) (hd : 0 ≤ δ) (he : δ ≤ 1)
    (hs : shift M ≤ 1/4) (hf : Small ε f)
    (hx : Function.Injective x) :
    M.price r (legs c x (adapt M x r)) *
        (∏ i, |source δ (adapt M x r i) f (c i) (x i)|) ≤
      exp M.loss * (tax M r * ε)^n * cover (5/4) x := by
  let a := adapt M x r
  have ha (i) : (a i).val ≤ r := (tick_le M (mul_pos hr (nearest_pos hx i))).trans
    (mul_le_of_le_one_right hr.le (nearest_upper x i))
  have hp (i : Fin n) :
      (r/(a i).val)^shift M * |source δ (a i) f (c i) (x i)| ≤
        ((factor M/r)^((5:ℝ)/4)*ε) * (density (x i) * (nearest x i)^(-((5:ℝ)/4))) := by
    rw [source,abs_mul,abs_of_pos (conversion_pos ..),← mul_assoc]
    refine le_trans (mul_le_mul
      (pay M hr hu hd he hs _ (nearest_pos hx i) (nearest_upper x i) (x i))
      (hf.component _ _) (abs_nonneg _) (mul_nonneg
        (Real.rpow_nonneg (div_nonneg (factor_pos M).le hr.le) _)
        (Real.rpow_nonneg (nearest_nonneg _ _) _))) ?_
    exact le_of_eq (by ring)
  refine le_trans (mul_le_mul_of_nonneg_right (price_bound M c x a hr hu ha)
    (prod_nonneg fun _ _ => abs_nonneg _)) ?_
  rw [mul_assoc (exp M.loss * _),← prod_mul_distrib]
  have hn (i : Fin n) : 0 ≤ (r/(a i).val)^shift M :=
    Real.rpow_nonneg (div_nonneg hr.le (a i).property.le) _
  have hm := M.cost_pos
  refine le_trans (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun i _ => mul_nonneg (hn i) (abs_nonneg _)) (fun i _ => hp i)) (by positivity)) ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,
    cover,weight,majorant,tax,mul_pow,mul_pow,mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem envelope (hf : Fit F) (hr : 0 < r) (hu : r ≤ 1) (hr' : 1 ≤ M.radius)
    (hs : shift M ≤ 1/4) (hd : 0 ≤ p.δ) (he : p.δ ≤ 1)
    {D : ℝ} (hD : 0 < D)
    (h : ∀ {I : Type} (u : I → Atlas.Space) (S : Finset I), Priced p M u r S D)
    (hε : 0 < ε) (ht : Small ε f) :
    Envelope p.K f (D*exp M.loss) (tax M r * ε) (5/4) := by
  refine ⟨mul_pos hD (Real.exp_pos _),mul_pos (tax_pos M hr) hε,by norm_num,
    p.continuous,?_⟩
  intro n c x hx
  have hv := adapt_valid M c x hr hu hr' hx
  have hl (i) : M.guard*(adapt M x r i).val ≤ 1 := by
    linarith only [adapt_small M x hr hx i,hu]
  rw [← read_source M c x (adapt M x r) p hf hv.2.1 hl hx f,abs_mul,abs_prod]
  refine (mul_le_mul_of_nonneg_right ((h _ _).2 _ hv)
    (prod_nonneg fun _ _ => abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (leg_price M c x hr hu hd he hs ht hx) hD.le).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end

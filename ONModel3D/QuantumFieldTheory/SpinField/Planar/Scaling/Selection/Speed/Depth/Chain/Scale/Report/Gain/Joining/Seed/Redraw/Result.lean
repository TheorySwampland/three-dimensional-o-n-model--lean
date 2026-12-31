module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A weighted redraw with calibrated local costs gives the same
finite trial for the predictions used to build the initial potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Finset MeasureTheory Reference
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (excess excess_mean loss_nonneg loss_test clip_test)
open Real (exp log)
open scoped Classical

open Filter

variable {A : Type} [Nonempty A] [Fintype A] {κ d H C : ℝ} {M L R j k start : ℕ}
    {v : Site} {ι : Type*} {l : Filter ι} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {e : ∀ i, Experiment A (Ω i)}

def target (Y : LocalArray A) (v : Site) (L R : ℕ) (i : Site) (x : Word A (8*R)) : ℝ :=
  Y (v+i) (3*L) (Reflect.slice i (3*L) x)

def Priced (l : Filter ι) (e : ∀ i, Experiment A (Ω i)) (M start j : ℕ) (d C : ℝ) : Prop :=
  ∀ v L, start ≤ L → ∀ R, 2*M*L^4 ≤ R → ∀ᶠ i in l,
    ∃ (Ψ : Type) (_ : MeasurableSpace Ψ)
      (w : Redraw A Ψ (2*R) (3*R+2*L) (8*R) (exp (d*(3*L:ℕ)))),
      w.Exact ((e i).law v (8*R)) ∧
      w.Costs (e i).law v (target ((e i).prediction d) v L R) (M*L^4) (3*R)
        (Redraw.cost j C d L R)

variable [MeasurableSpace A] {p : Letters A}

theorem Priced.trials (h : Priced l e M start j d C) (hM : 1 ≤ M) (hs : 1 ≤ start)
    (hd : 0 < d) (hC : 0 ≤ C) (hq : Arrives l (fun i => (e i).law) p)
    (hp : Lower p κ) (hκ : 0 < κ) :
    Trials l (fun i => (e i).law) (fun i => increments ((e i).prediction d))
      (Redraw.tariff M start j κ d C) := by
  intro v L hL R hR
  change start ≤ L at hL
  change 2*M*L^4 ≤ R at hR
  have hw : L ≤ M*L^4 := (le_self_pow₀ (hs.trans hL) (by decide : 4 ≠ 0)).trans
    (le_mul_of_one_le_left (Nat.zero_le _) hM)
  have hr : 2*(M*L^4) ≤ R := by rwa [← mul_assoc]
  have hn : 3*R+2*L+M*L^4 ≤ 8*R := by omega
  have hn' : 3*R+2*L ≤ 8*R := by omega
  obtain ⟨hm,hk⟩ := Redraw.limit_bound hd hn' κ L
  have hk' := (le_add_of_nonneg_right (by positivity :
    0 ≤ 2*(((box (8*R)).card:ℝ)*|log κ|+1))).trans hk
  filter_upwards [h v L hL R hR,hq.ratio hp hκ v (8*R)] with i hi ho B hB ξ he
  obtain ⟨Ψ,_,w,hw,hc⟩ := hi
  have hb := zero_le_one.trans hB
  have hpay := hc.pay (fun _ ht => (e i).marginal ht hn) hw ho.1 hm hk'
    (fun x z => by linarith only [ho.2 x z,hk]) hb he
  simp only [charge,area_increments]
  exact hpay.trans (mul_le_mul_of_nonneg_left (Redraw.price_bound hn' M start j κ d hC L) hb)

variable [MeasurableSingletonClass A]

theorem Priced.initial [l.NeBot] (h : Priced l e M start j d C) (hM : 1 ≤ M) (hs : 1 ≤ start)
    (hd : 0 < d) (hC : 0 ≤ C) (hq : Arrives l (fun i => (e i).law) p)
    (hp : Lower p κ) (hκ : 0 < κ) (hk : 0 < k) (hH : 1 ≤ H) (he : Estimates l e k d H) :
    let t := Redraw.tariff M start j κ d C
    ∃ f, Trial.Whole p f t.M t.core t.start t.K t.k t.c ∧
      Carrier.Decays p k (d/k/2) (2*budget H d k*(1-exp (-(d/k/2)))⁻¹) f :=
  he.initial hH hd hk hq (fun S x => (pow_pos hκ _).trans_le (hp.entries S x))
    (h.trials hM hs hd hC hq hp hκ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end

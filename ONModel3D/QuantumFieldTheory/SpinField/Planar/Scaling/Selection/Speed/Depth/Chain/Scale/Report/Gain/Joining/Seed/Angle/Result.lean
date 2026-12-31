module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Prediction
import Mathlib.Tactic.Positivity

/-! Assemble the microscopic trial from a single family of weighted
angular charts. Each fixed chart only needs to exist eventually. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)

open Filter Reference

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {k m M j start : ℕ} {H C d κ : ℝ} {p : Letters (Word A m)}
    {ι : Type*} {l : Filter ι} {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    {e : ∀ i, Experiment (Word A m) (X i)}

/-- The same chart realizes both the predictions and the score. -/
def Angular (l : Filter ι) (e : ∀ i, Experiment (Word A m) (X i)) (M start j : ℕ) (d C : ℝ) : Prop :=
  ∀ v ℓ, start ≤ ℓ → ∀ R, 2*M*ℓ^4 ≤ R → ∀ᶠ i in l,
    let E := Chart.errors j C d ℓ R
    let q := (e i).law v (8*R)
    ∃ L t, ∃ c : Chart A L m (8*R) (3*R) (3*R+2*ℓ) t ℓ,
      c.Fits q ∧ Nonempty (c.Realization (e i) v) ∧ c.Joint q E ∧
        Chart.Screen (e i) v (8*R) (3*R+2*ℓ) ℓ E

theorem Angular.priced (h : Angular l e M start j d C) (hM : 64 ≤ M)
    (hd : 0 < d) (hC : H ≤ C) (hH : 1 ≤ H) (hk : 4 ≤ k)
    (he : Estimates l e k d H) (hq : Arrives l (fun i => (e i).law) p)
    (hp : Lower p κ) (hκ : 0 < κ) :
    Priced l e M start (3+j) d (Chart.factor m*C) := by
  intro v ℓ hℓ R hR
  have hm : ∀ᶠ i in l, ∀ z : ↥(box (3*R+2*ℓ)),
      (∫ ω, |(e i).energy (v+z.val) (3*ℓ) ω|^(k+1) ∂(e i).μ.toMeasure) ≤ H :=
    eventually_all.mpr fun z => (he (v+z.val) (3*ℓ)).mono fun _ hi => hi.before
  filter_upwards [h v ℓ hℓ R hR,hm,hq.ratio hp hκ v (8*R)] with i hi hm' hpos
  obtain ⟨L,t,c,hw,⟨s⟩,hj,hs⟩ := hi
  have h₁ : 1 ≤ ℓ := (by decide : 1 ≤ 8).trans c.large
  have hd' := Nat.mul_le_mul_right (ℓ^4) hM
  have hr : 2*(M*ℓ^4) ≤ R := by rwa [← mul_assoc]
  have hlen : ℓ ≤ ℓ^4 := le_self_pow₀ h₁ (by decide)
  have hclear := Chart.clearance R m ℓ t c.short (by omega)
  have ht : t ≤ combine (3*R) m := by omega
  have hx := (Real.exp_pos (d*(3*ℓ:ℕ))).le
  have hm'' : ∀ z ∈ box (3*R+2*ℓ), (∫ ω, |(e i).energy (v+z) (3*ℓ) ω|^(k+1) ∂(e i).μ.toMeasure) ≤ H :=
    fun z hz => hm' ⟨z,hz⟩
  have hpr := s.predicted hj hd hs (by omega) hm'' (Chart.threshold hH hC hd hk _ _ _)
  refine ⟨_,_,c.redraw (2*R) ht hx,c.exact_redraw hx ht hclear hpos.1 hw,?_⟩
  have hfull := c.full
  refine hpr.costs (q := (e i).law) (v := v) hd' (by omega) (by omega) ht hx hclear
    (fun z _ x y hz => ?_)
    (Chart.rate j (zero_le_one.trans (hH.trans hC)) hd c.upper (by omega))
  apply congrArg ((e i).prediction d (v+z) (3*ℓ))
  funext a
  exact hz _ (Draw.shift_window z (Critical.Cut.box_subset (by omega : 3*ℓ ≤ M*ℓ^4) a.property))

theorem Angular.initial [l.NeBot] (h : Angular l e M start j d C) (hM : 64 ≤ M) (hs : 1 ≤ start)
    (hd : 0 < d) (hC : H ≤ C) (hH : 1 ≤ H) (hk : 4 ≤ k)
    (he : Estimates l e k d H) (hq : Arrives l (fun i => (e i).law) p)
    (hp : Lower p κ) (hκ : 0 < κ) :
    let t := Redraw.tariff M start (3+j) κ d (Chart.factor m*C)
    ∃ f, Trial.Whole p f t.M t.core t.start t.K t.k t.c ∧
      Carrier.Decays p k (d/k/2) (2*budget H d k*(1-exp (-(d/k/2)))⁻¹) f := by
  have hC' : 0 ≤ C := zero_le_one.trans (hH.trans hC)
  exact (h.priced hM hd hC hH hk he hq hp hκ).initial (by omega) hs hd
    (mul_nonneg (Chart.factor_pos _).le hC') hq hp hκ (by omega) hH he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine the scalar shortening estimate, the magnetic point
price and the small-hole replacement of a sensor. The magnetic
radius is chosen after the coefficient of its leg is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift)

def Local (u : Ultrafilter ℕ) (F : ℕ → Frame) (g : ℕ → Point 2 → ℝ)
    (p : ℕ → Site) (d : ℝ) (X : ℕ → Observable) (B : ℝ) : Prop :=
  ∀ᶠ i in u, Paid ((F i).region (p i) d) ((F i).site (g i)) (X i) B

structure Sensor (u : Ultrafilter ℕ) (F : ℕ → Frame) (g : ℕ → Point 2 → ℝ)
    (p : ℕ → Site) (d : ℝ) : Prop where
  point : ∃ M > (0:ℝ), Local u F g p d (fun i => (F i).point ((F i).position (p i))) M
  bare : ∀ ε > (0:ℝ), ∀ᶠ s in atTop, Local u F g p d (fun i =>
    (F i).point ((F i).position (p i)) -
      (F i).mask (exp (-s)) (p i) (g i) (shift (p i) (F i).bare)) ε

structure Shortens (u : Ultrafilter ℕ) (F : ℕ → Frame) (a b : ℕ → ℝ) (p : ℕ → Site)
    (g w : ℕ → Point 2 → ℝ) (d B : ℝ) : Prop where
  bound : Local u F g p d (fun i => leg (F i) (a i) (b i) (p i) (g i) (w i)) B
  small : ∀ ε > (0:ℝ), ∀ᶠ r in atTop, Local u F g p d (fun i =>
    leg (F i) (a i) (b i) (p i) (g i) (w i) -
      leg (F i) (a i) (exp (-r)) (p i) (g i) (w i)) ε

variable {F : ℕ → Frame} {a b : ℕ → ℝ} {p : ℕ → Site} {u : Ultrafilter ℕ}
    {g w : ℕ → Point 2 → ℝ} {φ : ℝ → ℝ} {v t d B : ℝ}

theorem endpoint (hc : Reference.Calibration u F a φ)
    (hg : Tendsto (fun i => g i ((F i).position (p i))) u (𝓝 v))
    (hw : Tendsto (fun i => w i ((F i).position (p i))) u (𝓝 t))
    (hs : Sensor u F g p d) (hb : Shortens u F a b p g w d B) :
    Endpoint u F a b p g w φ v t d B := by
  refine ⟨hb.bound, fun ε he => ?_⟩
  have hp : 0 < ε/3 := by positivity
  obtain ⟨M,hM,hm⟩ := hs.point
  rw [shrinking, eventually_curry_iff]
  filter_upwards [hb.small _ hp, tracking_close hc hg hw (div_pos hp hM)] with r hr hr'
  let c := coefficientValue φ r v t
  have hd : 0 < |c|+1 := by positivity
  filter_upwards [hs.bare _ (div_pos hp hd)] with s hq
  filter_upwards [hr,hr',hm,hq] with i hi hi' hmi hqi
  have ha := (hmi.smul (c - tracking (F i) (a i) r (p i) (g i) (w i))).mono
    ((lt_div_iff₀ hM).mp hi').le
  have hv := (hqi.smul c).mono ((mul_le_mul_of_nonneg_right (lt_add_one |c|).le
    (div_pos hp hd).le).trans_eq (mul_div_cancel₀ _ hd.ne'))
  have hm' := ha.sub hv
  rw [← leg_error (F i) (a i) (p i) (g i) (w i) φ v t (r,s)] at hm'
  exact (hi.trans hm').mono (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end

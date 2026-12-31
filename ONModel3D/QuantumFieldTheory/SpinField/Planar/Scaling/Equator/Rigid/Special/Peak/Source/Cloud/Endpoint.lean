module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Counterterm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Result
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Ring

/-! At a fixed scalar cutoff remove the spin cutoff first. A
single currying of the filters records this order. A price for
the difference from each physical leg transfers to a bound on
the discrepancy of the connected pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology
open Mixed (Table)
open Stress.Fixed
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Price (Paid)
open Source.Insertion (cov cov_comm)

def shrinking : Filter (ℝ × ℝ) := atTop.curry atTop

instance : shrinking.NeBot := by
  constructor
  intro he
  have hv : ∀ᶠ _ in shrinking, False := by simp [he]
  obtain ⟨_,h⟩ := (eventually_curry_iff.mp hv).exists
  exact h.exists.choose_spec

def coefficientValue (φ : ℝ → ℝ) (r a t : ℝ) :=
  (φ r + t * Reference.shiftValue φ 1) * a

def leg (F : Frame) (a b : ℝ) (z : Site) (g w : Point 2 → ℝ) :=
  a⁻¹ • F.insert b z g w

def model (F : Frame) (a : ℝ) (z : Site) (g : Point 2 → ℝ)
    (φ : ℝ → ℝ) (v t : ℝ) (q : ℝ × ℝ) :=
  corrected F (Reference.scalar F a) g z (exp (-q.1)) (exp (-q.2))
    (coefficientValue φ q.1 v t)

structure Endpoint (u : Ultrafilter ℕ) (F : ℕ → Frame) (a b : ℕ → ℝ) (z : ℕ → Site)
    (g w : ℕ → Point 2 → ℝ) (φ : ℝ → ℝ) (v t d B : ℝ) : Prop where
  bound : ∀ᶠ i in u, Paid ((F i).region (z i) d) ((F i).site (g i))
    (leg (F i) (a i) (b i) (z i) (g i) (w i)) B
  approx : ∀ ε > (0:ℝ), ∀ᶠ q in shrinking, ∀ᶠ i in u,
    Paid ((F i).region (z i) d) ((F i).site (g i))
      (leg (F i) (a i) (b i) (z i) (g i) (w i) -
        model (F i) (a i) (z i) (g i) φ v t q) ε

theorem pair_leg (F : Frame) (a b c : ℝ) (z : Site) (g w : Point 2 → ℝ) :
    F.pair b c z g w / a^2 =
      cov F g (leg F a b 0 g w) (leg F a c z g w) := by
  rw [leg,leg,cov_smul,cov_comm,cov_smul,cov_comm]
  change _ = a⁻¹ * (a⁻¹ * F.pair b c z g w)
  rw [← mul_assoc, ← sq, inv_pow, div_eq_inv_mul]

variable {F : ℕ → Frame} {a b c : ℕ → ℝ} {z : ℕ → Site} {d B C : ℝ}
    {u : Ultrafilter ℕ} {g w : ℕ → Point 2 → ℝ} {φ : ℝ → ℝ}
    {v t v' t' : ℝ}

def correlated (F : ℕ → Frame) (a : ℕ → ℝ) (z : ℕ → Site)
    (g : ℕ → Point 2 → ℝ) (φ : ℝ → ℝ) (v t v' t' : ℝ) (q : ℝ × ℝ) (i : ℕ) :=
  cov (F i) (g i) (model (F i) (a i) 0 (g i) φ v t q)
    (model (F i) (a i) (z i) (g i) φ v' t' q)

theorem endpoint_limit (hp : ∀ᶠ i in u, (F i).Pairing (g i) (z i) d d C)
    (hx : Endpoint u F a b 0 g w φ v t d B)
    (hy : Endpoint u F a c z g w φ v' t' d B) {P : ℝ × ℝ → ℝ}
    (hl : ∀ᶠ q in shrinking,
      Tendsto (correlated F a z g φ v t v' t' q) u (𝓝 (P q))) :
    Tendsto (fun i => (F i).pair (b i) (c i) (z i) (g i) (w i) / a i^2)
        u (𝓝 (limUnder shrinking P)) ∧ Tendsto P shrinking (𝓝 (limUnder shrinking P)) := by
  let f (i : ℕ) := (F i).pair (b i) (c i) (z i) (g i) (w i) / a i^2
  have hb : ∀ᶠ i in u, f i ∈ Icc (-(C*B*B)) (C*B*B) := by
    filter_upwards [hp,hx.bound,hy.bound] with i hi hxi hyi
    unfold f
    rw [pair_leg]
    exact abs_le.mp (hi.cov hxi hyi)
  obtain ⟨x,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f) hb
  have ht' : Tendsto f u (𝓝 x) := ht
  have ht'' : Tendsto P shrinking (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have hc : Continuous (fun r : ℝ => C*r*B + C*(r+B)*r) := by fun_prop
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      ((hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually_lt_const
        (by simpa only [mul_zero,zero_mul,add_zero] using he))).exists
    filter_upwards [hl,hx.approx r hr,hy.approx r hr] with q hq h₁ h₂
    rw [dist_comm]
    refine (le_of_tendsto (ht'.dist hq) ?_).trans_lt hr'
    filter_upwards [hp,hx.bound,hy.bound,h₁,h₂] with i hi hxi hyi hi₁ hi₂
    unfold f
    rw [pair_leg]
    exact cov_error hi hxi hyi hi₁ hi₂
  rw [ht''.limUnder_eq]
  exact ⟨ht',ht''⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end

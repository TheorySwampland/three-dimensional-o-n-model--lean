module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Expect

/-! Two finite-graph interfaces from the weighted projection
inequalities. Compare kernels before and after a bounded multiplier
as in os/vector/activate.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T : Type} [AddCommGroup T] [Fintype T]
  {β : ℝ} {q : Site →+ T} {g f : Weight T i j}

def component (e : Fin N) (u : T) (η : PeriodicConfig N T) : ℝ := (η u).val e

omit [AddCommGroup T] [Fintype T] in
theorem continuous_component (e : Fin N) (u : T) : Continuous (component e u) :=
  (EuclideanSpace.proj e).continuous.comp (continuous_subtypeVal.comp (continuous_apply u))

def yy (i : Fin N) (u v : T) (η : PeriodicConfig N T) : ℝ :=
  component i u η * component i v η

omit [AddCommGroup T] [Fintype T] in
theorem continuous_yy (i : Fin N) (u v : T) : Continuous (yy i u v) :=
  (continuous_component i u).mul (continuous_component i v)

def kernel (β : ℝ) (q : Site →+ T) (g : Weight T i j) (u v : T) : ℝ :=
  avg β q g (yy i u v)

def PositivePairs (β : ℝ) (q : Site →+ T) (i j : Fin N) : Prop :=
  ∀ u v : T, ∀ H : (T → Disc i j) → ℝ, Continuous H → (∀ w, 0 ≤ H w) →
    0 ≤ ∫ η, yy i u v η * H (fun t => spinProj i j (η t)) * torusWeight β q η
      ∂spinProduct N T

def CovarianceBound (β : ℝ) (q : Site →+ T) (i j : Fin N) : Prop :=
  ∀ g : Weight T i j, IsChargeWeight i j g → ∀ (d e : Transverse i j) (u v : T),
    let D := fun η : PeriodicConfig N T => ⟪d,(spinProj i j (η u)).val⟫_ℝ
    let E := fun η : PeriodicConfig N T => ⟪e,(spinProj i j (η v)).val⟫_ℝ
    |avg β q g (fun η => D η * E η) - avg β q g D * avg β q g E| ≤
      ‖d‖ * ‖e‖ * kernel β q g u v

theorem CovarianceBound.coordinate (hc : CovarianceBound β q i j)
    (hg : IsChargeWeight i j g) (d e : Residual i j) (u v : T) :
    |avg β q g (fun η => component d.val u η * component e.val v η) -
      avg β q g (component d.val u) * avg β q g (component e.val v)| ≤
      kernel β q g u v := by
  have hw := hc g hg (EuclideanSpace.single d 1) (EuclideanSpace.single e 1) u v
  simp only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul] at hw
  simp only [EuclideanSpace.single,PiLp.norm_single,norm_one,one_mul] at hw
  exact hw

theorem PositivePairs.weighted (hp : PositivePairs β q i j) (hg : IsChargeWeight i j g)
    (u v : T) (H : (T → Disc i j) → ℝ) (hc : Continuous H) (hn : ∀ w, 0 ≤ H w) :
    0 ≤ avg β q g (fun η => yy i u v η * H (fun t => spinProj i j (η t))) := by
  refine div_nonneg ?_ (hg.partition_pos β q).le
  have he := hp u v (fun w => H w * projected g w)
    (hc.mul (continuous_projected hg)) (fun w => mul_nonneg (hn w) (projected_pos hg w).le)
  refine he.trans_eq (integral_congr_ae ?_)
  filter_upwards with η
  change yy i u v η * (_ * multiplier g η) * torusWeight β q η =
    yy i u v η * _ * (torusWeight β q η * multiplier g η)
  ring

theorem PositivePairs.nonneg (hp : PositivePairs β q i j) (hg : IsChargeWeight i j g)
    (u v : T) : 0 ≤ kernel β q g u v := by
  simpa only [kernel,mul_one] using hp.weighted hg u v (fun _ => 1) continuous_const
    (fun _ => zero_le_one)

theorem PositivePairs.compare (hp : PositivePairs β q i j) (hg : IsChargeWeight i j g)
    (hf : IsChargeWeight i j f) {B : ℝ} (hb : ∀ w, projected f w ≤ B) (u v : T) :
    avg β q g (fun η => yy i u v η * multiplier f η) ≤ B * kernel β q g u v := by
  have h := hp.weighted hg u v (fun w => B - projected f w)
    (continuous_const.sub (continuous_projected hf)) fun w => sub_nonneg.mpr (hb w)
  let X := yy i u v
  let Y := fun η => yy i u v η * multiplier f η
  have hx := continuous_yy i u v
  have hy : Continuous Y := hx.mul (continuous_multiplier hf)
  have he : (fun η => yy i u v η * (B - projected f (fun t => spinProj i j (η t)))) =
      fun η => B * X η + (-1) * Y η := by
    funext η
    change X η * (B - multiplier f η) = B * X η + (-1) * (X η * multiplier f η)
    ring
  rw [he,avg_add β q hg (hx.const_mul B) (hy.const_mul (-1)),avg_const_mul,avg_const_mul] at h
  change avg β q g Y ≤ B * avg β q g X
  dsimp only [X] at *
  linarith only [h]

theorem PositivePairs.reweight (hp : PositivePairs β q i j) (hg : IsChargeWeight i j g)
    (hf : IsChargeWeight i j f) {b B : ℝ} (hb : 0 < b)
    (hw : ∀ w, b ≤ projected f w ∧ projected f w ≤ B) (u v : T) :
    kernel β q (g*f) u v ≤ (B/b) * kernel β q g u v := by
  have hl := (avg_bounds β q hg (continuous_multiplier hf) fun η =>
    hw (fun t => spinProj i j (η t))).1
  have hB : 0 ≤ B := hb.le.trans (hl.trans (avg_bounds β q hg (continuous_multiplier hf)
    (fun η => hw (fun t => spinProj i j (η t)))).2)
  rw [kernel,avg_reweight β q hg]
  exact (div_le_div₀ (mul_nonneg hB (hp.nonneg hg u v)) (hp.compare hg hf
    (fun w => (hw w).2) u v) hb hl).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Linear

/-! Convert a power saving on the first moment at every scale into the same saving for the second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

theorem Strong.tame (h : Strong 1 d B) (hd : 1 ≤ d)
    (a : Growth ν α C) (hr : d ≤ r) (hn : d*r ≤ N)
    (hk : 0 < K) (hc : Continuous X) (hs : DependsOn X (box r : Set Site))
    (hb : ∀ σ, |X σ| ≤ K)
    (hp : ∀ s, r ≤ s → prediction X s ≤ K * Single.price ν α r s) :
    Good N (predict N X) (B * (C * K * Single.price ν α r N)) := by
  have hr' := hd.trans hr
  have hrn := (Nat.le_mul_of_pos_left _ hd).trans hn
  have ht := Single.price_pos a.free α hr' (hr'.trans hrn)
  have hC := a.constant_pos
  refine h hr hn (by positivity) hc hs ?_ ?_
  · intro σ
    rw [pow_one]
    refine (hb σ).trans ((le_mul_of_one_le_right hk.le (Single.price_lower a hr' hrn)).trans_eq ?_)
    ring
  intro s hs hn'
  rw [pow_one]
  refine (hp _ hs).trans ((mul_le_mul_of_nonneg_left
    (Single.price_shift a hr' (hr'.trans hs) hn') hk.le).trans_eq ?_)
  ring

def UniformCenter (ν : State) (M : ℝ) :=
  ∀ r, 1 ≤ r → ∀ i σ, |Single.center r i σ| ≤ M * leg ν r

theorem residual (h : Strong 1 d B) (hd : 1 ≤ d)
    (a : Growth ν α C) (hc : UniformCenter ν M) (hm : 0 < M)
    (hr : d ≤ r) (hn : d*r ≤ N)
    (hx : Continuous X) (hs : DependsOn X (box r : Set Site))
    (hb : ∀ σ, |X σ| ≤ 1) (hi : |b| * leg ν r ≤ U) (hu : 0 < U)
    (i : Fin 2) (hp : ∀ s, r ≤ s →
      prediction (X - b • Single.spin i) s ≤ U * Single.price ν α r s) :
    Good N (predict N X - b • predict N (Single.spin i))
      (B * (C * (1+M*U+U) * Single.price ν α r N)) := by
  let Y := X - b • Single.center r i
  have hy : Continuous Y := hx.sub (continuous_const.smul ((Single.center_local (hd.trans hr)).continuous i))
  have hz : DependsOn Y (box r : Set Site) := by
    intro σ τ he
    simp only [Y,Pi.sub_apply,Pi.smul_apply,hs he,
      (Single.center_local (hd.trans hr)).support i he]
  rw [← linear hx ((Single.spin_local r).continuous i),
    ← tower hx ((Nat.le_mul_of_pos_left _ hd).trans hn)]
  refine h.tame hd a hr hn (by positivity) hy hz ?_ ?_
  · intro σ
    refine (abs_sub _ _).trans ((add_le_add (hb σ) ?_).trans (le_add_of_nonneg_right hu.le))
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left (hc r (hd.trans hr) i σ) (abs_nonneg b)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hi hm.le
  intro s hs
  have hg : Continuous (X - b • Single.spin i) :=
    hx.sub (continuous_const.smul ((Single.spin_local r).continuous i))
  have he := congrArg (fun W : Observable => Cube.avg s (fun σ => |W σ|)) (tower hx hs b i)
  rw [prediction_wall hy.measurable]
  have hv := hp s hs
  rw [prediction_wall hg.measurable] at hv
  exact he.trans_le (hv.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity))
    (Single.price_pos a.free α (hd.trans hr) ((hd.trans hr).trans hs)).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end

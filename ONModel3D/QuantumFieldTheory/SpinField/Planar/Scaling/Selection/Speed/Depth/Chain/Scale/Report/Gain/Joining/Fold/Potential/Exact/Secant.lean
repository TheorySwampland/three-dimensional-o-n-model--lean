module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Linear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use one interpolation family to bound a change of the ordinary argument of the marked field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean zeroMean_decays zeroMean_sum zeroMean_mean)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Ring (Step input)
open Actual.Update.Power (Form extract weightCost secantCost)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ e b B C c t D E : ℝ} {m d k : ℕ}
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H G U V : Layers A}

theorem coefficient {M : ℕ} (hk : 0 < k) {f : ℝ → Layers A}
    (hf : ∀ i ∈ range (M+1), Decays z k c C (f i)) (j : ℕ) :
    Decays z k c (weightCost M j*C) (extract M j f) := by
  rw [weightCost,sum_mul]
  exact Decays.sum (fun i hi => (hf i hi).scale (Update.Power.weight M j i)) hk

theorem secant {X : Type} [AddCommGroup X] [Module ℝ X] (hk : 0 < k)
    {P : X → Layers A} (hp : Form d P) (v w : X) (ht : 0 < t) (ht' : t ≤ 1) (hC : 0 ≤ C)
    (hf : ∀ i ∈ range (d+1), Decays z k c C (P (v+(i:ℝ) • w))) :
    Decays z k c (t*(secantCost d*C)) (P (v+t • w) - P v) := by
  rw [hp.secant,secantCost,sum_mul,mul_sum]
  refine Decays.sum (fun j _ => ?_) hk
  have he := (coefficient hk (f := fun r => P (v+r • w)) hf (j+1)).scale (t^(j+1))
  refine he.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (Update.Power.weightCost_nonneg _ _) hC))
  rw [abs_of_pos (pow_pos ht _),pow_succ']
  exact mul_le_of_le_one_right ht.le (pow_le_one₀ ht.le ht')

def Estimate (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (z : Letters A) (d k : ℕ) (δ c C : ℝ) : Prop :=
  ∀ {D : ℝ} {H V : Layers A}, 0 < D → Decays q (input d k) δ D H →
    Decays q (input d k) δ D V →
    Decays z k c (C*D^(d+1)) (forward hc hq z d H V)

def factor (d : ℕ) (C : ℝ) := secantCost (d+1)*(C*(1+((d+1:ℕ):ℝ))^(d+1))

theorem Estimate.first (h : Estimate hc hq z d k δ c C)
    (hk : 0 < k) (hC : 0 < C) (hH : Decays q (input d k) δ 1 H)
    (hV : Decays q (input d k) δ 1 V) (ht : 0 < t) (ht' : t ≤ 1)
    (hG : Decays q (input d k) δ t G) :
    Decays z k c (t*factor d C) (forward hc hq z d (H+G) V - forward hc hq z d H V) := by
  let F (x : Input A 0) := forward hc hq z d x.1.1 x.2.1
  let v : Input A 0 := ((H,0),(V,0))
  let w : Input A 0 := ((t⁻¹ • G,0),(0,0))
  have hu : Decays q (input d k) δ 1 (t⁻¹ • G) := by
    simpa only [abs_of_pos (inv_pos.mpr ht),inv_mul_cancel₀ ht.ne'] using hG.scale t⁻¹
  have hw (i : ℕ) (hi : i ∈ range (d+1+1)) :
      Decays z k c (C*(1+((d+1:ℕ):ℝ))^(d+1)) (F (v+(i:ℝ) • w)) := by
    change Decays _ _ _ _ (forward hc hq z d (H+(i:ℝ) • t⁻¹ • G) (V+(i:ℝ) • 0))
    rw [smul_zero,add_zero]
    refine h (by positivity) ?_ (hV.mono le_rfl le_rfl (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    have he := Residual.sum_layers (Update.Ring.input_pos _ hk) hH (hu.scale i)
    rw [abs_of_nonneg (Nat.cast_nonneg _),mul_one] at he
    exact he.mono le_rfl le_rfl (add_le_add le_rfl
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))))
  have h₀ := secant hk (forward_form hc hq z 0 d) v w ht ht' (by positivity) hw
  simp only [v,w,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_inv_smul₀ ht.ne',smul_zero,add_zero] at h₀
  exact h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end

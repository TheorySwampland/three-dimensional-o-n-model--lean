module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Group all finite translations by unit direction. Local vectors
give an explicit bound for the resulting unit differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Tier (Slim lo)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {hh : Homogeneous p}
    {X Y Z : Hilbert p} {k m n N : ℕ} {d D c C M : ℝ}

open Critical.Cut (box_subset)

variable {B : ↥(box 1) → Hilbert p} {R : Site → Hilbert p}

def FixedOn (hp : ∀ S x, 0 < entries p S x) (n : ℕ) (X : Hilbert p) :=
  ∀ r ≥ n, lo hp r X = X

theorem fixed_expand (hp : ∀ S x, 0 < entries p S x) (f : Word A n → ℝ) :
    FixedOn hp n ((Hilbert.tests p).expand (box n) f) :=
  fun _ hr => (Hilbert.sample p hp).localize_expand (box_subset hr) f

theorem FixedOn.sub (hx : FixedOn hp n X) (hy : FixedOn hp n Y) : FixedOn hp n (X-Y) := by
  intro r hr
  rw [map_sub,hx r hr,hy r hr]

theorem FixedOn.slim (hx : FixedOn hp n X) (hk : 1 ≤ k) (hd : 0 < d)
    (hv : NormLE p k D X) : Slim hp k d (2*exp (d*n)*D) X := by
  have hD : 0 ≤ D := lpNorm_nonneg.trans hv.2
  have he : 1 ≤ exp (d*n) := Real.one_le_exp (by positivity)
  refine ⟨⟨hv.1,hv.2.trans (le_mul_of_one_le_left hD
    (one_le_mul_of_one_le_of_one_le (by norm_num) he))⟩,fun r => ?_⟩
  by_cases hr : n ≤ r
  · rw [hx (r+1) (by omega),hx r hr,sub_self]
    exact (NormLE.zero p k).2.trans (by positivity)
  have ha : 1 ≤ exp (d*n) * exp (-(d*r)) := by
    rw [← Real.exp_add,← sub_eq_add_neg,← mul_sub]
    exact Real.one_le_exp (mul_nonneg hd.le (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_not_gt (fun h => hr h.le)))))
  refine (Tier.step_lp hk hv r (r+1) (hp := hp)).2.trans ?_
  exact (show D+D = 2*D by ring).trans_le ((le_mul_of_one_le_right (by positivity) ha).trans_eq (by ring))

def displacement (hh : Homogeneous p) (N : ℕ) (R : Site → Hilbert p) :=
  ∑ v ∈ box N, (translate hh (-v) (R v) - R v)

def pathCost (d : ℝ) (N : ℕ) (M : ℝ) :=
  (box N).card*(N*(2*(1-exp (-d))⁻¹*exp (d*N)*(2*exp (d*N)*M)))

theorem displace (hh : Homogeneous p) (hk : 2 ≤ k) (hd : 0 < d)
    (hr : ∀ v ∈ box N, FixedOn hp N (R v) ∧ NormLE p k M (R v)) :
    ∃ B : ↥(box 1) → Hilbert p, (∀ u, Slim hp k d (pathCost d N M) (B u)) ∧
      displacement hh N R = flow hh B := by
  let T := fun v => partPath hh N (-v) (R v)
  refine ⟨fun u => ∑ v ∈ box N, T v u,fun u => ?_,?_⟩
  · have he := Slim.sum (show 1 ≤ k by omega) (box N) (fun v hv =>
      partPath_slim (v := -v) hh hk hd ((hr v hv).1.slim (by omega) hd (hr v hv).2) u N)
    simpa only [sum_const,nsmul_eq_mul,pathCost,T] using he
  rw [displacement,sum_congr rfl fun v hv => path_eq hh (neg_inside hv) (R v)]
  simp only [flow,T,map_sum,← sum_sub_distrib]
  rw [sum_comm]

theorem shifts_flow (hk : 1 ≤ k) (hd : 0 < d) (hB : ∀ u, Slim hp (2*k) d D (B u))
    (hh : Homogeneous p) :
    Couple.Shifts hh (2*k) (d/2) (D*exp d*(1-exp (-(d/2)))⁻¹) (flow hh B) := by
  refine ⟨0,fun u => canon hp (B u),fun u => (hB u).decays (by omega) hd,?_⟩
  have he (u) := Contact.summed_canon hp hk (half_pos hd) ((hB u).decays (by omega) hd)
  simp only [flow,he,zero_smul,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Restore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Collect weighted errors modulo translations and constants. Absorb the price of the finite sum only after fixing the requested accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward

open Filter Finset Reference MeasureTheory
open Recovery.Letter (Word)
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale sharpen)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zero_decays sharpen_decays
  zeroMean_sum zeroMean_decays Slim lp_smul)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE ApproxShifts flow)
open Update (Layers)
open scoped Classical

variable {A I T : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter I} {p q : I → Letters A} {a : I → ℝ} {d k n : ℕ}
    {F G H U V : I → Layers A} {D e b : ℝ}
    {hp : ∀ i S x, 0 < entries (p i) S x} {hh : ∀ i, Homogeneous (p i)}
    {X Y : ∀ i, Hilbert (p i)} {S : Finset T}
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)

theorem scalar {p : Letters A} (h : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    {X : Hilbert p} {t D C : ℝ} (hC : 0 ≤ C)
    (hx : NormLE p k D (X-t • (Hilbert.tests p).one)) :
    ApproxShifts h hp k e C D X := by
  refine ⟨t,fun _ => 0,fun _ => Slim.zero.mono le_rfl hC,?_⟩
  simpa only [flow,map_zero,sub_zero,sum_const_zero,add_zero] using hx

theorem multiply {p : Letters A} {h : Homogeneous p}
    {hp : ∀ S x, 0 < entries p S x} {ε : ℝ} {X : Hilbert p}
    (hk : 1 ≤ k) (a : ℝ) (hx : ApproxShifts h hp k e D ε X) :
    ApproxShifts h hp k e (|a| * D) (|a| * ε) (a • X) := by
  obtain ⟨t,F,hF,he⟩ := hx
  refine ⟨a*t,fun u => a • F u,fun u => (hF u).smul hk _,?_⟩
  have hf : flow h (fun u => a • F u) = a • flow h F := by
    simp only [flow,smul_sum,map_smul,smul_sub]
  rw [hf,mul_smul,← smul_add,← smul_sub]
  exact lp_smul he a

def Shift (l : Filter I) (a : I → ℝ) (hh : ∀ i, Homogeneous (p i))
    (hp : ∀ i S x, 0 < entries (p i) S x) (k n : ℕ) (X : ∀ i, Hilbert (p i)) : Prop :=
  ∃ e > (0:ℝ), ∃ u : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ i in l,
    ApproxShifts (hh i) (hp i) k e (C*a i^(-(u:ℝ))) (C*a i^n) (X i)

theorem Shift.of_norm (hh : ∀ i, Homogeneous (p i)) (hp : ∀ i S x, 0 < entries (p i) S x)
    (h : ∀ᶠ i in l, ∃ c : ℝ, NormLE (p i) k (a i^n) (X i-c • (Hilbert.tests (p i)).one)) :
    Shift l a hh hp k n X := by
  refine ⟨1,one_pos,0,1,zero_le_one,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨c,hc⟩ := hi
  rw [Nat.cast_zero,neg_zero,Real.rpow_zero,one_mul,one_mul]
  exact scalar _ _ zero_le_one hc

theorem Shift.make {u : ℕ} (he : 0 < e)
    (h : ∀ᶠ i in l, ApproxShifts (hh i) (hp i) k e
      (a i^(-(u:ℝ))) (a i^n) (X i)) :
    Shift l a hh hp k n X :=
  ⟨e,he,u,1,zero_le_one,h.mono fun _ hi => by rw [one_mul,one_mul]; exact hi⟩

theorem Shift.congr (h : Shift l a hh hp k n X) (he : ∀ᶠ i in l, X i = Y i) :
    Shift l a hh hp k n Y := by
  obtain ⟨c,hc,u,C,hC,h⟩ := h
  refine ⟨c,hc,u,C,hC,?_⟩
  filter_upwards [h,he] with i hi hv
  rwa [← hv]

theorem Shift.scale (h : Shift l a hh hp k n X) (hk : 1 ≤ k) (t : ℝ) :
    Shift l a hh hp k n (fun i => t • X i) := by
  obtain ⟨c,hc,u,C,hC,h⟩ := h
  refine ⟨c,hc,u,|t| * C,by positivity,?_⟩
  filter_upwards [h] with i hi
  rw [mul_assoc,mul_assoc]
  exact multiply hk _ hi

theorem Shift.add (h : Shift l a hh hp k n X) (g : Shift l a hh hp k n Y)
    (hy : PositiveScale l a) (hk : 1 ≤ k) :
    Shift l a hh hp k n (fun i => X i + Y i) := by
  obtain ⟨c,hc,u,C,hC,h⟩ := h
  obtain ⟨b,hb,v,D,hD,g⟩ := g
  refine ⟨min c b,lt_min hc hb,max u v,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,g,hy.pos,hy.zero.eventually_le_const one_pos] with i hi gi ha hu
  rw [add_mul,add_mul]
  refine ((hi.mono (min_le_left c b) le_rfl le_rfl).add
    (gi.mono (min_le_right c b) le_rfl le_rfl) hk).mono le_rfl ?_ le_rfl
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha hu
      (neg_le_neg (Nat.cast_le.mpr (le_max_left ..)))) hC)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha hu
      (neg_le_neg (Nat.cast_le.mpr (le_max_right ..)))) hD)

theorem Shift.sub (h : Shift l a hh hp k n X) (g : Shift l a hh hp k n Y)
    (hy : PositiveScale l a) (hk : 1 ≤ k) :
    Shift l a hh hp k n (fun i => X i - Y i) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.scale hk (-1)) hy hk

theorem Shift.sum {G : T → ∀ i, Hilbert (p i)}
    (h : ∀ j ∈ S, Shift l a hh hp k n (G j))
    (hy : PositiveScale l a) (hk : 1 ≤ k) :
    Shift l a hh hp k n (fun i => ∑ j ∈ S, G j i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine Shift.of_norm _ _ ?_
    filter_upwards [hy.pos] with i hi
    refine ⟨0,?_⟩
    rw [sum_empty,zero_smul,sub_zero]
    exact (NormLE.zero _ _).mono (pow_nonneg hi.le _)
  | @insert j s hj ih =>
    simpa only [sum_insert hj] using (h j (mem_insert_self ..)).add
      (ih (fun i hi => h i (mem_insert_of_mem hi))) hy hk

theorem Shift.finish (h : Shift l a hh hp k (n+1) X) (hy : PositiveScale l a) :
    ∃ e > (0:ℝ), ∃ u : ℕ, ∀ᶠ i in l,
      ApproxShifts (hh i) (hp i) k e (a i^(-(u:ℝ))) (a i^n) (X i) := by
  obtain ⟨c,hc,u,C,_,h⟩ := h
  refine ⟨c,hc,u+1,?_⟩
  filter_upwards [h,Residual.absorb_nat hy (Nat.lt_succ_self n) C,
    absorb hy (show -((u+1:ℕ):ℝ) < -(u:ℝ) by push_cast; linarith) C] with i hi ht hu
  exact hi.mono le_rfl hu ht

theorem combine {G : T → I → Layers A} {L : T → ℝ}
    (hf : ∀ j ∈ S, Light l p 2 (G j))
    (h : ∀ j ∈ S, Shift l a hh hp k n (fun i => summed (p i) (G j i)))
    (hy : PositiveScale l a) (hk : 1 ≤ k) :
    Shift l a hh hp k n (fun i => summed (p i) (∑ j ∈ S, L j • G j i)) := by
  let X (j : T) (i : I) := L j • summed (p i) (G j i)
  have hx := Shift.sum (S := S) (G := X)
    (fun j hj => (h j hj).scale hk (L j)) hy hk
  refine hx.congr ?_
  filter_upwards [Light.distribute (S := S) (G := fun j i => L j • G j i)
    (fun j hj => (hf j hj).scale _)] with i hi
  rw [hi]
  exact sum_congr rfl fun j _ => (summed_scale _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward
end

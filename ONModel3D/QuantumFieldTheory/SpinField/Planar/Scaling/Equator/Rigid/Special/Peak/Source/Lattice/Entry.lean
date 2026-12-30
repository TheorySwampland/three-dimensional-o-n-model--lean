module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.Positivity

/-! At a fixed positive chord cutoff the entire neighborhood of
coincidence vanishes identically. Off coincidence, convergence of
the tested two-hole covariance suffices even with moving sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

def weighted (t s ε : ℝ) (x : Point 2) (u : ℝ) (y : Point 2) :=
  movingGate s ε (lengthLog t s x u) y * (2 * (b t s x ⬝ᵥ y))

def ideal (P : LengthPair) (t s ε h : ℝ) (x : Point 2) (u : ℝ) (y : Point 2) :=
  weighted t s ε x u y * carried P t s x u (Diagonal.probe h (atPoint s x)) y

theorem gate_vanish {t s ε : ℝ} {x : Point 2} {u : ℝ} {y : Point 2} (hε : 0 < ε)
    (h : distanceSq t s x u y ≤ ε) : movingGate s ε (lengthLog t s x u) y = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hε).mpr h))

variable {ι : Type*} {l : Filter ι} {τ σ r : ι → ℝ} {v p : ι → Point 2}
    {t s u ε : ℝ} {x y : Point 2} {w : ι → Window}

theorem weighted_limit (ht : Tendsto τ l (𝓝 t)) (hs : Tendsto σ l (𝓝 s))
    (hx : Tendsto v l (𝓝 x)) (hu : Tendsto r l (𝓝 u)) (hy : Tendsto p l (𝓝 y))
    (hp : 0 < s) (ε : ℝ) :
    Tendsto (fun i => weighted (τ i) (σ i) ε (v i) (r i) (p i)) l
      (𝓝 (weighted t s ε x u y)) := by
  have hd := ((distanceSq_limit ht hs hx hu hy hp).div_const ε).sub_const 1
  exact ((smoothTransition.continuous.tendsto _).comp hd).mul
    ((vector_limit ht hs hx hy hp).const_mul 2)

theorem coefficient_limit (ht : Tendsto τ l (𝓝 t)) (hs : Tendsto σ l (𝓝 s))
    (hx : Tendsto v l (𝓝 x)) (hu : Tendsto r l (𝓝 u)) (hy : Tendsto p l (𝓝 y))
    (hp : 0 < s) (hy' : y ≠ 0) (ha : Tendsto (fun i => (w i).a) l (𝓝[>] 0))
    (hL : Tendsto (fun i => (w i).L) l atTop) (ε : ℝ) :
    Tendsto (fun i => coefficient (w i) (τ i) (σ i) ε (v i) (r i) (p i)) l
      (𝓝 (weighted t s ε x u y)) := by
  have ha' := (tendsto_nhdsWithin_iff.mp ha).1.const_mul 4
  rw [mul_zero] at ha'
  refine (weighted_limit ht hs hx hu hy hp ε).congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0, hL.eventually_ge_atTop (‖y‖+1),
    hy.norm.eventually_le_const (lt_add_one _), ha'.eventually_lt hy.norm (norm_pos_iff.mpr hy'),
    (tendsto_nhdsWithin_iff.mp ha).2] with i h₁ h₂ h₃ h₄ h₅
  simp only [coefficient, weighted, cut_one h₁ (h₃.trans h₂), cut_zero h₅ h₄.le,
    one_mul, sub_zero]

theorem entry_limit {F : ι → Frame} {z : ι → Site} {a : ι → ℝ} {h : ℝ} {P : LengthPair}
    (ht : Tendsto τ l (𝓝 t)) (hs : Tendsto σ l (𝓝 s)) (hx : Tendsto v l (𝓝 x))
    (hu : Tendsto r l (𝓝 u)) (hy : Tendsto (fun i => (F i).position (z i)) l (𝓝 y))
    (hp : 0 < s) (hε : 0 < ε) (ha : Tendsto (fun i => (w i).a) l (𝓝[>] 0))
    (hL : Tendsto (fun i => (w i).L) l atTop)
    (hd : y ≠ 0 → Tendsto
      (fun i => drive (F i) (w i) (τ i) (σ i) h (v i) (r i) (z i) / a i ^ 2) l
      (𝓝 (carried P t s x u (Diagonal.probe h (atPoint s x)) y))) :
    Tendsto (fun i => entry (F i) (w i) (τ i) (σ i) ε h (v i) (r i) (z i) / a i ^ 2) l
      (𝓝 (ideal P t s ε h x u y)) := by
  by_cases hy' : y = 0
  · subst y
    have hz : distanceSq t s x u 0 = 0 := by simp [distanceSq, radius]
    have hv := (distanceSq_limit ht hs hx hu hy hp).eventually_le_const (hz.trans_lt hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv] with i hi
    simp only [entry, coefficient, gate_vanish hε hi, mul_zero, zero_mul, zero_div, ideal,
      weighted, dotProduct_zero]
  simp only [entry, mul_div_assoc]
  exact (coefficient_limit ht hs hx hu hy hp hy' ha hL ε).mul (hd hy')


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Clock

/-! Uniform estimates on all bounded Borel probes. The maximizing
probe can move on the lattice, and the distance to the first plane
needs only physical separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame Space wave)
open Detection.Mixing (borel Advances Priced Tested Projection)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {N p q : ι → ℕ} {P : Fiber}
    {C D : Frame P l} {K : Family N Detection.Positive.Axial.width}
    {d a b y s t : ℝ} {x v : P.E} {ξ : ℝ → P.E}

open ContinuousLinearMap (adjoint)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Detection.Mixing (borel_norm)
variable {r : ι → ℕ} {F : Observable} {A ε : ℝ}

def Allowed (k : ℕ) (F : Observable) : Prop :=
  IsBoundedObservable F ∧ DependsOn F (box k : Set Site) ∧ prediction F k ≤ 1

theorem zero_allowed (k : ℕ) : Allowed k 0 :=
  ⟨.of_continuous continuous_const,fun _ _ _ => rfl,by
    have h := Stress.Fixed.prediction_smul (0:ℝ) (0:Observable) k
    rw [zero_smul,abs_zero,zero_mul] at h
    exact h.trans_le zero_le_one⟩

theorem allowed_bound (ht : Current.BoundedTwist) :
    ∃ A > (0:ℝ), ∀ k p : ℕ, 2 ≤ k → 8*k < p → ∀ F, Allowed k F →
      ‖borel p F‖ ≤ A := by
  obtain ⟨D,hD,hd⟩ := cost_inner ht
  refine ⟨D,hD,fun k p hk hp F hF => ?_⟩
  rw [borel_norm hF.1 hF.2.1 (by omega)]
  exact (mirror_le_prediction_bounded free_at_chi (by omega) hD
    (hd _ hk) hF.1 hF.2.1 hp).trans (mul_le_of_le_one_right hD.le hF.2.2)

theorem split_radius (hn : Tendsto N l atTop) (hs : 0 < s) (hb : 8 < b) :
    (∀ᶠ i in l, 2 ≤ ⌊s * N i⌋₊) ∧
      ∀ᶠ i in l, 8 * ⌊s * N i⌋₊ < ⌊b * s * N i⌋₊ := by
  have hp : 0 < b := by linarith
  have hv : Tendsto (fun i => ((8*⌊s * N i⌋₊ : ℕ):ℝ)/N i) l (𝓝 (8*s)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using
      (radius_limit hn hs).const_mul (8:ℝ)
  exact ⟨((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually_ge_atTop 2,
    (time_order hn hv (radius_limit hn (mul_pos hp hs)) (mul_lt_mul_of_pos_right hb hs)).1⟩

theorem tested_uniform [CompleteSpace P.E] {u : Ultrafilter ι}
    {C : Frame P (u : Filter ι)} {T : P.E →L[ℝ] P.E}
    (h : Tested C T r p A) (ht : Current.BoundedTwist)
    (hr : ∀ᶠ i in u, 2 ≤ r i) (hp : ∀ᶠ i in u, 8*r i < p i)
    (hi : Function.Injective T) (ha : 0 ≤ A) (v : P.E)
    (hv : A * ‖adjoint T v‖ < ε) :
    ∀ᶠ i in u, ∀ F, Allowed (r i) F → |⟪borel (p i) F,C.lift i v⟫_ℝ| ≤ ε := by
  classical
  let Bad (i : ι) (F : Observable) := Allowed (r i) F ∧ ε < |⟪borel (p i) F,C.lift i v⟫_ℝ|
  let X (i : ι) := if g : ∃ F, Bad i F then g.choose else 0
  have hx (i) : Allowed (r i) (X i) := by
    unfold X
    split
    · rename_i g
      exact g.choose_spec.1
    exact zero_allowed _
  obtain ⟨x,hx',hw⟩ := h.factor ht hr hp hi ha zero_lt_one (X := X) (.of_forall hx)
  rw [mul_one] at hx'
  have h₁ : |⟪T x,v⟫_ℝ| < ε := by
    rw [← T.adjoint_inner_right]
    exact ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right hx' (norm_nonneg _))).trans_lt hv
  filter_upwards [(hw v).abs.eventually_le_const h₁] with i hi' F hF
  by_contra! hh
  have g : ∃ F, Bad i F := ⟨F,hF,hh⟩
  have hb : Bad i (X i) := by rw [show X i = g.choose from dite_eq_left g]; exact g.choose_spec
  exact hb.2.not_ge hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

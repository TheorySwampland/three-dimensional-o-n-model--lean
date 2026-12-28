module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table
import Mathlib.Tactic.FunProp

/-! Continuity of conditional mutual information for fixed white
tables. Each endpoint pair uses the upper limit of its own free
avoidance fraction. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum betaChi)
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open Ramp (Panel Label truth)
open Ramp.White (base same)
open Ramp.Dual (cost)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open UniqueCFT.Entropy (cmi)
open scoped Topology
variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H N M D C ν : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {L R Y : Panel}

def excess (μ : ProbabilityMeasure (SpinConfiguration 2)) (X : ℝ) (A B T : Finset Label) :=
  let f := cost same base (Ramp.White.law μ X)
  f (A ∪ B ∪ T) + f B - f (A ∪ B) - f (B ∪ T)

theorem cmi_excess (μ : ProbabilityMeasure (SpinConfiguration 2)) (X : ℝ)
    {A T : Finset Label} (hd : Disjoint A T) (B : Finset Label) :
    cmi (Ramp.White.H μ X) A B T = excess μ X A B T := by
  have hi : (A ∪ B) ∩ (B ∪ T) = B := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.elim (fun ha => h.2.resolve_right (disjoint_left.mp hd ha)) id,
      fun h => ⟨Or.inr h,Or.inl h⟩⟩
  have hm := sum_union_inter (s₁ := A ∪ B) (s₂ := B ∪ T) (f := Ramp.White.charge μ X)
  rw [hi,← union_assoc,union_assoc A B B,union_self] at hm
  unfold cmi Ramp.White.H excess
  linarith only [hm]

theorem excess_limit (hμ : IsFreeBoundaryState betaChi μ) (X : ℝ) (A B T : Finset Label) :
    Tendsto (fun Λ => excess (XY.freeLaw betaChi Λ) X A B T) atTop (𝓝 (excess μ X A B T)) := by
  rw [free_unique hμ free_at_chi]
  have hf (Z) := Stability.free_cost (A := Z) X betaChi_pos.le (Ramp.White.bounded free_at_chi X Z)
  exact (((hf (A ∪ B ∪ T)).add (hf B)).sub (hf (A ∪ B))).sub (hf (B ∪ T))

def background (S : Finset Site) (Y : Panel) := truth S ∪ Y.read

theorem cross_excess (hμ : IsFreeBoundaryState betaChi μ) (X : ℝ) (g : Ramp.Gap c r J)
    (hl : L.support ⊆ g.left.band) (hu : R.support ⊆ g.right.band) (Y : Panel) (A : Finset Site) :
    g.cross (Ramp.White.table hμ X) L R Y A =
      excess μ X L.read (background (J ∪ A) Y) R.read := by
  have hd := Ramp.read_disjoint ((g.side.mono_left hl).mono_right hu)
  unfold Ramp.Gap.cross
  rw [background,Ramp.truth_union,union_assoc,union_comm (truth A)]
  exact cmi_excess _ _ hd _

def control (C D M : ℝ) (m r : ℕ) (H Q : ℝ) (U V : Finset Site) (F : Site → Site → ℝ) :=
  2 * coefficient C D M m r * (H^25 * (∑ x ∈ U, ∑ y ∈ V, F x y)
    + 2 * ((125 + 4500 * Q) * (r:ℝ)^3)^2 / H)

theorem control_limit (hμ : IsFreeBoundaryState betaChi μ) (S U V : Finset Site)
    (hh : 1 ≤ H) (Q : ℝ) {f : Finset Site → ℝ} {z : ℝ}
    (ht : Tendsto f atTop (𝓝 z))
    (hf : ∀ᶠ Λ in atTop, f Λ ≤ control C D M m r H Q U V (fun x y => miss μ S x y Λ)) :
    z ≤ control C D M m r H Q U V (avoidance μ S) := by
  let F := fun δ : ℝ => control C D M m r H Q U V (fun x y => avoidance μ S x y + δ)
  have he : Continuous F := by unfold F control; fun_prop
  have he' : Tendsto F (𝓝[>] 0) (𝓝 (control C D M m r H Q U V (avoidance μ S))) := by
    simpa only [F,add_zero] using (he.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto he'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have h (x : ↥U) (y : ↥V) := escape hμ S x.val y.val (show 0 < δ from hδ)
  refine le_of_tendsto ht ?_
  filter_upwards [hf,eventually_all.mpr (fun x => eventually_all.mpr (h x))] with Λ hΛ hv
  refine hΛ.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x hx => sum_le_sum fun y hy => ?_) (by positivity)) le_rfl)
      (mul_nonneg (by norm_num) (coefficient_nonneg ..)))
  exact (hv ⟨x,hx⟩ ⟨y,hy⟩).le

theorem passage (a : Calibration μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (hl : L.Fits g.left.band M) (hu : R.Fits g.right.band M) (hv : Y.Fits U M)
    (hd : 1 ≤ H) {Q : ℝ} (ho : ∃ K : Finset (Site × Site), S = K.biUnion rect ∧ (K.card : ℝ) ≤ Q)
    {f : Finset Site → ℝ} {z : ℝ} (ht : Tendsto f atTop (𝓝 z))
    (he : ∀ᶠ Λ in atTop, ∀ (l : L.support ⊆ Λ) (u : R.support ⊆ Λ) (v : Y.support ⊆ Λ),
      f Λ = info l u (panel Y (boxSum μ r) v) μ r S) :
    z ≤ control C D M m r H Q L.support R.support (avoidance μ S) := by
  apply control_limit a.free _ _ _ hd _ ht
  filter_upwards [he,eventually_ge_atTop L.support,eventually_ge_atTop R.support,
    eventually_ge_atTop Y.support,eventually_ge_atTop (move c (box (4*r)))] with Λ e l u v h
  rw [e l u v]
  exact finite_info_base l u (panel Y (boxSum μ r) v) a s g hw hr hl hu
    (panel_nonneg Y _ v) (panel_price Y _ v (NonGaussian.Threshold.boxSum_pos a.free _) s.price hv)
    h hd ho

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

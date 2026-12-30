module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Event-wise price of the Gaussian report in the middle of a
separating gap, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Fisher

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord)
open White (Tag Sample)
open Bridge (tags panel table)
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)

variable {Λ S U : Finset Site} {D W : Finset White.Tag} {X : ℝ}
    {K L : Type} [Fintype K] [Fintype L]
    {A : Bridge.Channel ↥Λ K} {B : Bridge.Channel ↥Λ L}

variable (a : Bridge.Layout A X D) (b : Bridge.Layout B X W) (σ : SpinConfiguration 2)

local notation "T" => NonGaussian.Bridge.Prediction.observedSites Λ S
local notation "G" => NonGaussian.Bridge.freeGraph (le_of_lt (coupling_pos β)) Λ
local notation "μ" => volumeLaw β Λ 0 σ

variable [Coupling β] in
include a b in
theorem layout_tail (hd : Disjoint D W) (hν : ResamplesWindow β U μ)
    (hu : U ⊆ Λ) (hs : S ⊆ U) (hw : ∀ j ∈ D ∪ W, j.1 ∈ U)
    {t : ℝ} (ht : 0 < t) :
    (∫ p, tail t (Budget.Centered.logDensity β μ X U S (D ∪ W) p - Budget.Centered.logDensity β μ X U S D p) ∂White.law μ X) ≤
      8 + (2 * Fintype.card L) *
        ∑ j, B.amp j ^ 4 * (A.join B).estimate G T (NonGaussian.Bridge.Prediction.coord (B.color j) (B.atSite j)) 4 := by
  let l := a.join b hd
  let P := White.law μ X
  let F := change A B G T
  have hf := change_pins A B G T
  have hm := change_meas A B G T
  have he (p : White.Sample) : F (l.project p) =
      l.entry (coupling_pos β).le S p - a.entry (coupling_pos β).le S p := by
    simp only [F,change,Bridge.Layout.entry,l,Bridge.Layout.project_join]
    rfl
  have hp := l.entry_integrable σ (coupling_pos β).le S
  have hq := a.entry_integrable σ (coupling_pos β).le S
  have hi : Integrable (F ∘ l.project) P :=
    (hp.sub hq).congr (ae_of_all _ fun p => (he p).symm)
  have hj : Integrable F ((A.join B).joint G T).toMeasure := by
    have ht : Integrable id (P.map (F ∘ l.project)) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable
        (hm.comp l.project_meas).aemeasurable).mpr hi
    have hx : P.map (F ∘ l.project) = ((A.join B).joint G T).toMeasure.map F :=
      l.projected_law σ (coupling_pos β).le hm hf
    rw [hx] at ht
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mp ht
  have ha := identify (White.law_density X hν hs
    (show ∀ j ∈ D, j.1 ∈ U from fun j hj => hw j (mem_union_left _ hj)))
    (a.density σ (coupling_pos β).le (hs.trans hu))
  have hb := identify (White.law_density X hν hs hw)
    (l.density σ (coupling_pos β).le (hs.trans hu))
  have hv : Measurable fun q => tail t (F q) :=
    measurable_const.mul ((hm.sub measurable_const).max measurable_const)
  have hn : Bridge.UsesPins T (fun q => tail t (F q)) :=
    fun ξ η y => congrArg (tail t) (hf ξ η y)
  refine le_trans ?_ (change_tail _ _ _ _ hj ht)
  rw [← l.integral_project σ (coupling_pos β).le hv hn]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ha,hb] with p h₁ h₂
  change Budget.Centered.logDensity β μ X U S D p = a.entry (coupling_pos β).le S p at h₁
  change Budget.Centered.logDensity β μ X U S (D ∪ W) p = l.entry (coupling_pos β).le S p at h₂
  exact congrArg (tail t) ((congrArg₂ (· - ·) h₂ h₁).trans (he p).symm)

private theorem sum_tail {J : Type} [Fintype J] {f : J → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (h : ∀ i, f i ≤ v^2) :
    8 + (2 * Fintype.card J) * ∑ i, f i ≤ (3 + 2 * Fintype.card J * v)^2 := by
  have hi : (∑ i, f i) ≤ Fintype.card J * v^2 := by
    apply le_trans (sum_le_sum (s := univ) fun i _ => h i)
    rw [sum_const, card_univ, nsmul_eq_mul]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by positivity))) ?_
  linarith only [sq_nonneg ((Fintype.card J:ℝ) * v),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) hv]

variable {E M C γ : ℝ} {R : ℕ} {ν : Channel.State}

variable [Coupling β] in
theorem panel_event (a : Bridge.Calibration β ν E C γ) (Y : Panel) {Z : ℝ}
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hp : Z / X ≤ M / NonGaussian.boxSum ν R)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (hν : ResamplesWindow β U μ) (hu : U ⊆ Λ) (hs : S ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (hw : Y.Fits U Z) (hv : Bridge.Limited D Z)
    (he : Disjoint D (Bridge.tags Y))
    (hc : ∀ x ∈ Y.support, move x (box (R+1)) ⊆ Λ)
    (ht : ∀ x ∈ Y.support, Disjoint S (move x (box R))) (e : Set White.Sample) :
    (∫ p in e, max (Budget.Centered.logDensity β μ X U S (D ∪ Bridge.tags Y) p - Budget.Centered.logDensity β μ X U S D p) 0
      ∂White.law μ X) ≤
        (3 + 4 * (Y.support.card * (Z / X) * (Fisher.factor E C γ * (1+M) *
          (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)))) * Real.sqrt ((White.law μ X).real e) := by
  have hf := factor_pos a
  have hy := Row.boxSum_pos a.free R
  let v := Z / X * (Fisher.factor E C γ * (1+M) * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3))
  have h₁ (j) (hj : j ∈ D ∪ Bridge.tags Y) : j.1 ∈ U := by
    rcases mem_union.mp hj with hj|hj
    · exact hd _ hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact hw.1 hx
  have h₂ (j) (hj : j ∈ D) := hu (hd j hj)
  have h₃ : Y.Fits Λ Z := ⟨hw.1.trans hu, hw.2⟩
  have hi : Integrable (fun p => Budget.Centered.logDensity β μ X U S (D ∪ Bridge.tags Y) p - Budget.Centered.logDensity β μ X U S D p)
      (White.law μ X) :=
    (White.log_integrable ..).sub (White.log_integrable ..)
  apply tail_event hi (by positivity) _ e
  intro t he'
  refine (layout_tail (Bridge.Layout.of_table D X h₂) (Bridge.Layout.of_panel Y X h₃.1)
    σ he hν hu hs h₁ he').trans ?_
  refine (sum_tail (v := v) (by unfold v; positivity)
    (panel_fourth a Y hx hz hm hp hmass h₂ h₃ hv hc ht)).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  push_cast
  unfold v
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end

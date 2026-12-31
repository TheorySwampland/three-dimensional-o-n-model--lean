module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Absorb
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Scale
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Tail
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Estimate
import Mathlib.Tactic

/-! Uniform resistance with the actual positive-field sign law. A
single box size is used across the entire logarithmic-to-power
window. Large levels use the two direct field legs. Small levels
use the common-offset family and the two block estimates. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance

open Filter MeasureTheory
open Cylinder.Sign (Space period)
open Density (choose_rate failure sparse)
open Resistance.Spread (families)

variable {N : ℕ+} {β : ℝ} {r : ℕ} [NeZero r] {cap : ℕ+ → ℝ}

theorem estimate (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hcap : ∀ᶠ L in Shape.widths, cap L ≤ wide L)
    (hA : Anchored N β r cap) (hD : Depleted N β r cap) :
    Estimate N β r cap := by
  obtain ⟨a,c,A,ha,hc,hA,hanchor⟩ := hA
  obtain ⟨C,hC,ht⟩ := Radius.tail hN hβ
  obtain ⟨W,hW,hw⟩ := failure (N := N) hβ ha hC
  obtain ⟨R⟩ := choose_rate hβ hc hW C
  let k : ℕ := 16384
  let H := k^3 + 1
  have hd : 0 < R.d := by have := R.length; omega
  obtain ⟨C₀,D,hC₀,hD,hgap⟩ := hD W R.τ (R.loss a k) 64 ((R.d:ℝ)*64)
    hW R.truncate (R.loss_pos ha (by decide)) (by norm_num) (by positivity)
  obtain ⟨B,hB,hscale⟩ := Radius.scale r hc hC₀ hd hcap
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 ((R.late.eventually hw).and
    ((R.small ha).and ((eventually_gt_atTop 0).and (eventually_ge_atTop (20*H)))))
  refine Route.of_late hN hβ R.positive (by norm_num [H,k] : 256 < H)
    ⟨s₀,B,(box (5*H)).card * (A+D+(R.d:ℝ)^3) + (families H k).card + 1,hB,by positivity,?_⟩
  filter_upwards [hscale,hanchor,hgap] with L hL h₁ h₂ h hh hV
  obtain ⟨hu,hv,hv',hl⟩ := hL h hh hV
  refine ⟨hu,hv,?_⟩
  intro s h₀ hs i
  obtain ⟨hw',he,hs',hH⟩ := hs₀ s h₀
  obtain ⟨hsize,hinj⟩ := hl s hs
  have ht' := ht (period r L) h hh hu
  have hn := R.size hs'
  have hn' : (↑(R.d*s):ℝ) ≤ (R.d:ℝ)*64 * Real.log L.val := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  refine le_trans ?_ (R.absorb hA hD (box (5*H)).card (families H k).card s)
  refine sparse R hβ hh hu ha hC ht' (k := k) le_rfl (Nat.lt_succ_self _)
    hs' hH hinj he ?_ i
  intro j
  exact hw' (period r L) h hh hu _ ht' _ _ _ _ j
    (h₁ h hh hV.2 _ hn hsize j) (h₂ h hh ⟨hv',hV.2⟩ _ hn hn' j j)

theorem full (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hA : Anchored N β r wide) (hD : Depleted N β r wide) :
    Estimate N β r wide :=
  estimate hN hβ (.of_forall fun _ => le_rfl) hA hD

theorem result (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hA : Sign.Anchors N β r) (hD : Sign.Depletion N β r) :
    Sign.Uniform N β r :=
  estimate hN hβ (cap := fun L => L.val) (.of_forall le_wide) hA hD

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Origin
import Mathlib.Tactic.Linarith

/-! Uniform substitution of exact boxes by a white panel. The finite
volume and the pinned spins enter only through the interior window
and its separation from the candidate sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (boxSum)
open Equator.Window
open Equator.Window.Ramp (Panel truth ball Gap)
open Equator.Window.Ramp.Shell (Auxiliary.gain Auxiliary.price)
open Equator.Window.Ramp.Shell.Fisher (factor)
open Equator.Window.Ramp.Budget.Geometry (region_middle)
open Equator.Window.Ramp.Budget.Plan (limited mask)
open Equator.Window.Ramp.Budget.Plan.Grid (tolerance separation panelConstant eventually_magnetic)
open Equator.Window.Ramp.Budget.Plan.Scale (State margin step precision whitePrice)
open Equator.Prior.Sheet (window blank blank_read window_core window_subset gap_window)
open Detect (Coupling Row)
open Detect.Window.Ramp.Shell (Origin)
open Detect.Window.Ramp.Budget.Plan (Grid regular_of_current)
open Detect.Window.Ramp.Budget.Trial.Relay (FreeExterior)

theorem region_window {β : ℝ} {ν : State} {R : ℕ} {N : ℝ} {c : Site} {D J : Finset Site} (t : Grid β ν R N)
    (G : Gap c R D) : t.W G J ⊆ move c (box (2*R)) :=
  region_middle.trans (G.middle_band.trans (Bridge.band_cover G))

theorem estimate (htw : Current.BoundedTwist) (o : Origin) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) [Coupling β], Row β ν →
    ∀ {R i : ℕ} {c : Site} {Λ J : Finset Site}
    (σ : SpinConfiguration 2) (t : Grid β ν R N) (G : Gap c R ∅), (R:ℝ) * Thermal.m β ≤ 1 → 0 < R →
    move c (box (20*R)) ⊆ Λ → J ⊆ window c R → t.Matches o.a o.C i →
    1/G.width ≤ N^t.β → N^(4*o.d.p) ≤ R →
    t.average (t.U G J) (t.W G J)
      (Auxiliary.gain (volumeLaw β Λ 0 σ) (boxSum ν R) (window c R) (truth J) G) ≤
      ENNReal.ofReal (o.d.C / (N^o.d.α)^2 * (1 + Auxiliary.price (volumeLaw β Λ 0 σ)
        (boxSum ν R) (window c R) (truth J) G (t.W G J)) / 2) := by
  let B := max 1 (500*4*factor o.E o.A o.γ*o.C)
  have hf : step o.J ≤ tolerance o.α := by
    have := o.margin_le
    unfold tolerance separation
    linarith only [this,o.mesh]
  filter_upwards [regular_of_current htw o.growth.pos o.growth.constant o.calibration o.mesh 4,
    Grid.eventually_prepared o.growth.pos o.growth.small o.mesh hf o.C 4 B (by norm_num),
    eventually_magnetic o.growth.pos o.C (panelConstant o.α o.C o.J) o.J,
    eventually_ge_atTop (o.D + 12)] with N hr hp hm hN
  intro β ν _ hν R i c Λ J σ t G hmass hR hΛ hJ ht hw hRN
  have p := hp t ht.growth ht.constant ht.steps
    ((pow_le_pow_right₀ t.size.one (by have := o.d.degree; omega : 4 ≤ 4*o.d.p)).trans hRN)
  let μ := volumeLaw β Λ 0 σ
  let W := t.W G J
  let V := window c R
  let Z := 2 * precision t.α ν R t.r
  have hx := hν.boxSum_pos R
  have hz : 0 ≤ Z := mul_nonneg zero_le_two
    (Detect.Window.Ramp.Budget.Plan.Scale.precision_pos hν _ t.resolution.inner t.outer).le
  have hu : 2*Z/boxSum ν R ≤ 4*whitePrice ν t.α R t.r := by
    have hd : precision t.α ν R t.r / boxSum ν R ≤ whitePrice ν t.α R t.r := by
      simpa only [one_mul] using t.precision_bound (F := 1) (r := R) (by rw [one_mul])
    unfold Z
    rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  have hW : W ⊆ move c (box (2*R)) := region_window t G
  have hv : W ⊆ V := hW.trans window_core
  have hP : G.P ⊆ V := gap_window G
  have hj : J ∪ W ∪ G.P ⊆ V := union_subset (union_subset hJ hv) hP
  have hd : Disjoint G.P W := G.middle_inner.mono_right region_middle
  have hμ := window_region β hR hΛ σ
  have hμ' := (hμ _ (Subset.refl _)).window
  have hy : ∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel W s).Fits W Z := fun _ hs => t.tight_fits W hs le_rfl
  have h₀ : blank.Fits V Z := ⟨empty_subset _,fun _ hx => (notMem_empty _ hx).elim⟩
  obtain ⟨hh,hh',hi,_⟩ := t.size.clearance
  have hn : 1 ≤ N := t.size.one
  have hcost (e : Set Ramp.White.Sample) :
      (∫ q in e, max (Detect.Window.Ramp.Budget.Centered.increment β μ (boxSum ν R) V J G.P W (mask blank W) q) 0
        ∂Ramp.White.law μ (boxSum ν R)) ≤
        N^10 * Real.sqrt ((Ramp.White.law μ (boxSum ν R)).real e) := by
    have hb : mask blank W = blank := by simp [mask,blank]
    rw [hb]
    refine (tail (o.finiteCover β) o.positive.le hR hΛ σ (union_subset hJ hP) hh hh' hW
      (fun x hx y hy => (t.distance G x hx y hy).trans_eq (dist_eq_norm x y).symm) e).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hi' : 1/(N^(-(4*t.β))) ≤ N :=
      hi.trans (Real.rpow_le_self_of_one_le hn (by linarith only [t.size.small]))
    have h3 := pow_le_pow_left₀ (by positivity) hi' 3
    have hD := o.positive.le
    calc
      _ ≤ o.D * N^3 + 12 * N^3 := add_le_add (mul_le_mul_of_nonneg_left h3 hD)
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hn))
      _ = (o.D + 12) * N^3 := by ring
      _ ≤ N * N^3 := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = N^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn (by norm_num)
  have hq (s) (hs : s ∈ Set.Icc (0:ℝ) 1) (q : t.Visit (t.U G J)) :
      q.Withheld W μ (boxSum ν R) V J G.P blank (t.panel W s) B := by
    obtain ⟨hproj,hstab⟩ := hr β ν t G hmass ht.growth ht.constant ht.steps p hw hμ
      (FreeExterior.finite (window_subset hΛ) σ) hj hd hx hz hu h₀ (hy s hs) q
    exact q.finite hμ hw hj hd (hy s hs).1 (limited hz h₀ (hy s hs) hv).2 hproj hstab
      (le_max_left ..) hcost
  have hi := t.inductive_finite (o.calibration β ν hν) hmass σ p
    (by rw [ht.steps,ht.growth]; exact o.margin_le)
    (by rw [ht.constant]; exact le_max_right ..) hμ' (window_subset hΛ) hd hv hx hz hu h₀ hy hq
  rw [blank_read,union_empty] at hi
  have hk : 4*o.d.α ≤ tolerance t.α := by rw [ht.growth]; exact o.narrow
  have hquarter := t.quarter_of_inductive G hμ' hw hd p (zero_le_one.trans (le_max_left ..)) hk hi
  exact t.paid_average G hx le_rfl hμ' hP hv (by rw [Ramp.sites_truth]; exact hJ)
    (Detect.Window.Ramp.Budget.Plan.Pulse.domination hν σ (hv.trans (window_subset hΛ))) hw p.large hk
    (by rw [ht.growth,ht.constant,ht.steps]; exact hm) hquarter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end

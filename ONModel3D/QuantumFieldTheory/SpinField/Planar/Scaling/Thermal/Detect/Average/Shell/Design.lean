module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Sorted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Corridor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Combining the true-set avoidance estimates and the magnetic plan
bounds, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report
open Filter
open scoped ENNReal

variable {ν : Channel.State} {d : Rate} {l n B q : ℕ} {M δ m K C E γ α : ℝ}
    {g : Problem n M δ m B}

namespace Problem
open Scaling.Equator.Window.Ramp.Shell.Problem

variable (β) in
variable [Coupling β] in
/-- Only single-step plans are needed. A plan may depend on the
old labels but precedes the choice of the panels on the child gaps. -/
def probes (g : Problem n M δ m B) (ν : Channel.State) (d : Rate)
    (q : ℕ) (K : ℝ) : Prop :=
  ∀ k : ℕ, ∀ u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n), ∀ (G : Gap g.y g.R ∅) (j : ℕ),
    let N := Ramp.ratio g.R j
    G.Q ⊆ g.W → Ready d g.R G.width N → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (t : Auxiliary.Plan (Problem.μ β g) (boxSum ν B) g.W (g.seen k u) G d N Ω),
        (∀ ω, ∃ S : Finset (Site × Site), g.J ∪ t.A ω = S.biUnion Layer.rect ∧
          (S.card : ℝ) ≤ N^q) ∧
        Bridge.Mean β ν t.ρ G.left.band G.right.band (fun ω => g.J ∪ t.A ω) g.Λ g.R
          (K / N^(Bridge.exponent (d.p+1) (q+1))) ∧

        (∀ i, Measurable (fun ω => (t.Y ω).weight i)) ∧
        (∀ i, MeasurableSet {ω | i ∈ (t.Y ω).support}) ∧
        (∀ i, MeasurableSet {ω | i ∈ t.A ω})

theorem setup (a : Bridge.Calibrated E C γ) (d : Rate) (l q : ℕ) (hk : 0 ≤ K)
    (hc : 72 * |betaChi| ≤ d.C) :
    ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop, ∀ (β : ℝ) (ν : Channel.State) [Coupling β],
      Row β ν → (B:ℝ) * Thermal.m β ≤ 1/2 → ∀ {n : ℕ} {M δ : ℝ} (g : Problem n M δ m B),
      Range d l M δ m → (Problem.probes β g) ν d q K →
        (Problem.Setup β g) ν d ((M*m^3)^d.p) (m^l) := by
  obtain ⟨z, hz⟩ := eventually_atTop.1 (Bridge.compares_measurable a d q hk)
  filter_upwards [eventually_ge_atTop z] with m hm
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2*m^l)^(4*d.p)))]
    with B hb hs
  intro β ν _ hν hmass n M δ g h hp
  have hc' : 72 * |β| ≤ d.C := by
    refine le_trans ?_ hc
    rw [abs_of_pos hν.pos, abs_of_pos (hν.pos.trans_le hν.le)]
    exact mul_le_mul_of_nonneg_left hν.le (by norm_num)
  refine ⟨hν, hb, h.positive, hc', h.threshold.trans h.unit_bound, h.upper,
    h.sides.trans h.unit_bound, hs, ?_⟩
  intro k u hu G j hq he ht hr
  obtain ⟨Ω, inst, t, ho, ha, hw, hy, hn'⟩ := hp k u hu G j hq he ht hr
  let N := Ramp.ratio g.R j
  have hN : m ≤ N := h.base.trans (h.lower.trans ht)

  have ht' := g.limited (k := k) hu (zero_le_one.trans h.fixed) (zero_le_one.trans h.one)
  have hh := h.one.trans hN
  have hn := h.normal.trans hN
  have hs₁ := (Problem.normalize g) hν hb (h.local_cap ht) hh hn
  have hs₂ := Problem.normalize (N := N) (p := d.p) g hν hb le_rfl hh hn
  have hcmp := hz N (hm.trans hN) β ν hν G (Problem.row_bound g hν hmass) he g.σ (g.seen k u)
    (Row.boxSum_pos hν B) (g.seen_local _ _) g.core g.contains
    g.room ht' hs₁ hs₂ t
  rw [g.seen_truth] at hcmp
  exact ⟨Ω, inst, t, fun L R hL hR h₁ h₂ =>
    hcmp ho ha L R hL hR h₁ h₂ hw hy hn'⟩

end Problem

/-- Uniform local data use two finite powers for box counts and
the corresponding powers for avoidance. No recursive information
bound or terminal panel is required of the data. -/
def Designs (d : Rate) (l : ℕ) (α : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ M : ℝ, 1 ≤ M → ∀ δ : ℝ, ∀ hδ : 0 < δ,
    ∃ (q j : ℕ) (K C : ℝ), 0 ≤ K ∧ 2048 * d.C ^ 2 ≤ C ∧
      ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop, ∀ (β : ℝ) (ν : Channel.State) [Coupling β],
        Row β ν → (B:ℝ) * Thermal.m β ≤ 1/2 → ∀ g : Problem n M δ m B,
        (Problem.probes β g) ν d q K ∧
        ∀ i : Fin n, ∀ u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n), ∃ (Ω : Type) (_ : MeasurableSpace Ω),
          Nonempty (Mark β g hδ ν i u (l*d.p+1) j K C α Ω)

theorem Designs.input (a : Bridge.Calibrated E C γ)
    (h : Designs d l α) (hc : 72 * |betaChi| ≤ d.C) (hl : Power d l) (ha : 0 < α) :
    Input := by
  refine ⟨l, α, ha, ?_⟩
  intro n hn M hM δ hδ
  obtain ⟨q,j,K,F,hk,hf,hp⟩ := h n hn M hM δ hδ
  have hb : 0 < F := by nlinarith [d.constant]
  refine ⟨F, hb, ?_⟩
  filter_upwards [range_eventually hl hM hδ, hp, Problem.setup a d l q hk hc,
    bounds a d l j hk] with m hm hs hu hv
  filter_upwards [hs, hu, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*m))] with B hg ht hr
  intro β ν hν hmass g
  let _ : Coupling β := ⟨hν.pos, hν.le⟩
  obtain ⟨hw, hw'⟩ := hg β ν hν hmass g
  exact hv β ν hν g hm (Problem.row_bound g hν hmass) hn hr hf (ht β ν hν hmass g hm hw) hw'

theorem Designs.average (a : Bridge.Calibrated E C γ)
    (h : Designs d l α) (hc : 72 * |betaChi| ≤ d.C) (hl : Power d l) (ha : 0 < α) :
    Detect.Mesh.Root.Block.ShellAverage :=
  Shell.average (h.input a hc hl ha)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Problem

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos boxSum_mono)
open Budget.Buffer (price part)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open White (labels)
open scoped Classical

variable {n B : ℕ} {M δ m E C γ h Z : ℝ} {ν : Channel.State}
    (g : Problem n M δ m B)

private theorem simplify_price {v : ℝ} (a : Bridge.Calibration β ν E C γ) (hb : 0 < B)
    (hh : 0 < h) (hz : 0 ≤ Z) (hs : v ≤ (15*B : ℝ)^3)
    {R : ℕ} (hr : R ≤ B) (hl : h * B ≤ R+1) :
    v * (Z / NonGaussian.boxSum ν B) * (Fisher.factor E C γ * (1+Z) *
        (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)) ≤
      15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3 := by
  have hc := Fisher.factor_pos a
  have hx := Row.boxSum_pos a.free B
  have hy := Row.boxSum_pos a.free R
  have ht : 0 < h * B := by positivity
  have hu := div_le_div₀ hx.le (Row.boxSum_mono a.free hr) (pow_pos ht 3)
    (pow_le_pow_left₀ ht.le hl 3)
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hs (show 0 ≤ Z / NonGaussian.boxSum ν B by positivity))
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Fisher.factor E C γ * (1+Z)))
    (by positivity) (by positivity))
  exact le_of_eq (by field_simp)

variable [Coupling β] in
theorem buffer (a : Bridge.Calibration β ν E C γ) (hb : 0 < B)
    (hmass : (B:ℝ) * Thermal.m β ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1) (hz : 0 ≤ Z) {V W : Finset Site}
    (Y : Panel) (hy : Y.Fits g.W Z) (hv : V ⊆ g.W) (hw : W ⊆ g.W)
    (hs : ∀ x ∈ W, ∀ y ∈ V, 3*(h*g.R) ≤ dist x y) :
    Budget.Buffer.price (Problem.μ β g) (NonGaussian.boxSum ν B) g.W V W Y (h*g.R) ≤
      15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3 := by
  let R := ⌊h * B⌋₊
  let Q := Budget.Buffer.part Y (Budget.Buffer.side W Y.support (h*g.R))
  let L := Budget.Buffer.part Y (Budget.Buffer.center W Y.support (h*g.R))
  have hr : R ≤ B := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hu)
  have hl : h * B ≤ R+1 := (Nat.lt_floor_add_one _).le
  have hq : Q.support ⊆ Y.support := Budget.Buffer.side_subset
  have hL : L.support ⊆ Y.support := sdiff_subset
  have hL' := hL.trans hy.1
  have hQ' := hq.trans hy.1
  have ht := union_subset hv hw
  have hS : sites (truth (V ∪ W) ∪ Q.read) ⊆ g.W := by
    rw [sites_union, sites_truth, sites_read]
    exact union_subset ht hQ'
  have hd : ∀ j ∈ Bridge.tags Q, j.1 ∈ g.Λ := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact g.contains (hQ' hx)
  have hZ : Bridge.Limited (Bridge.tags Q) Z :=
    Bridge.tags_limited hz (show Q.Fits g.W Z from ⟨hQ',fun i hi => hy.2 i (hq hi)⟩)
  have hsep : ∀ x ∈ L.support, Disjoint (V ∪ W) (move x (box R)) := by
    intro x hx
    refine disjoint_left.mpr fun y hy hm => ?_
    have he := Budget.Buffer.center_away hs x hx y hy
    have hi := Bridge.in_cube.mp hm
    rw [dist_comm] at hi
    exact he.not_ge (hi.trans ((Nat.floor_le (by positivity : 0 ≤ h * B)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g.unit_le) hh.le)))
  have he : truth (V ∪ W) ∪ Q.read ∪ ∅ = White.labels (V ∪ W) (Bridge.tags Q) := by
    rw [union_empty, White.labels, Bridge.tags_read]
  have h₁ : sites L.read ⊆ g.W := by rw [sites_read]; exact hL'
  have h₂ : sites ∅ ⊆ g.W := by simp [sites]
  change cmi (H (Problem.μ β g) (NonGaussian.boxSum ν B) g.W) (truth (V ∪ W) ∪ Q.read) ∅ L.read ≤ _
  rw [cmi_eq _ _ hS h₂ h₁]
  refine le_trans ?_ (simplify_price a hb hh hz (g.size hb hL') hr hl)
  exact Fisher.finite a g.σ L (Row.boxSum_pos a.free _) hz hz
    (div_le_div_of_nonneg_left hz (Row.boxSum_pos a.free _) (Row.boxSum_mono a.free hr))
    (Length.window_mono (Length.in_band a.free.band) hr hmass)
    hd ⟨hL'.trans g.contains, fun x hx => hy.2 x (hL hx)⟩ hZ
    (Bridge.tags_apart disjoint_sdiff) (ht.trans g.contains) he
    (fun _ hx => g.margin hb (hL' hx) hr) hsep

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem
end

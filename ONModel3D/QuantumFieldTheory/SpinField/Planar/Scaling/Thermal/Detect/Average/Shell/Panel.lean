module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Average
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! Panel selection with arbitrary prior observations, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian

open Stress.Fixed.Construction.Displacement.Report

variable {ν : Channel.State} {X : ℝ} {U : Finset Site} {D : Finset Label}
    {c : Site} {r : ℕ} {L R : Panel} {d : Rate} {N : ℝ}

namespace Auxiliary
open Scaling.Equator.Window.Ramp.Shell.Auxiliary

variable (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Label)
    (g : Gap c r ∅)

variable {ν X U D g}

theorem fee_le (hν : ResamplesWindow β U ν) {W : Finset Site}
    {Y : Panel} (hw : W ⊆ g.middle) (hy : Y.support ⊆ W) :
    fee ν X U D g Y ≤ price ν X U D g W := by
  have h := reveal (submodular hν X)
    (truth_disjoint (g.middle_inner.mono_right hw)) Y.read D
  have hz : cmi (H ν X U) (truth g.P) (D ∪ truth W) Y.read = 0 := by
    apply private_channels hν X
    rw [sites_read]
    exact fun i hi => mem_union_right _ ((mem_truth _ _).mpr (hy hi))
  rwa [hz, add_zero] at h

theorem splice (hν : ResamplesWindow β U ν) {Y : Panel} {A : Finset Site}
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (hy : Y.support ⊆ g.middle) (ha : A ⊆ g.middle) :
    error ν X U D g Y ≤ error ν X U D g.left L + error ν X U D g.right R +
      (Auxiliary.gain ν X U D g Y A + Auxiliary.cross ν X U D L R Y A) := by
  have hp := g.middle_inner.mono_right ha
  have hq := g.middle_outer.mono_right ha
  have hm : cmi (H ν X U) (truth g.P) (D ∪ L.read ∪ truth g.left.Q)
      (Y.read ∪ truth A ∪ truth g.Q) = 0 := by
    apply private_channels hν X
    rw [sites_union, sites_union, sites_read, sites_truth, sites_truth]
    have he : g.middle ∪ g.Q ⊆ g.left.Q := by simpa only [empty_union] using g.far
    have hs := (union_subset_union (union_subset hy ha) (Subset.refl _)).trans he
    exact fun i hi => mem_union_right _ ((mem_truth _ _).mpr (hs hi))
  have hn : cmi (H ν X U) (truth g.Q) (D ∪ R.read ∪ truth g.right.P)
      (Y.read ∪ truth A ∪ L.read) = 0 := by
    apply private_channels hν X
    rw [sites_union, sites_union, sites_read, sites_truth, sites_read]
    have he : g.middle ∪ g.left.band ⊆ g.right.P := by simpa only [empty_union] using g.near
    have hs := (union_subset_union (union_subset hy ha) hl).trans he
    exact fun i hi => mem_union_right _ ((mem_truth _ _).mpr (hs hi))

  have hs := submodular hν X
  have es := two_ends hs (truth_disjoint g.left.apart)
    (truth_disjoint g.right.apart.symm)
    (disjoint_union_right.mpr ⟨truth_read _ Y, truth_disjoint hp⟩)
    (disjoint_union_right.mpr ⟨truth_read _ Y, truth_disjoint hq⟩)
    (truth_read g.Q L) (read_disjoint (g.side.mono hl hr)) hm hn
  have ep := reveal hs (truth_disjoint hp) (truth g.Q) (D ∪ Y.read)
  rw [union_assoc] at ep
  change error ν X U D g Y ≤ Auxiliary.gain ν X U D g Y A + _ at ep
  change cmi (H ν X U) (truth g.P) (D ∪ (Y.read ∪ truth A)) (truth g.Q) ≤
    error ν X U D g.left L + error ν X U D g.right R + Auxiliary.cross ν X U D L R Y A at es
  exact ep.trans (by linarith only [es])

variable {Ω : Type} [MeasurableSpace Ω]

theorem Plan.select (t : Plan ν X U D g d N Ω) (hν : ResamplesWindow β U ν)
    (he : t.Compares L R) (hm : 1 ≤ N ^ d.α)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band) :
    ∃ Y : Panel, Y.Fits g.band (N ^ d.p) ∧ fee ν X U D g Y ≤ d.C * N ^ d.α ∧
      error ν X U D g Y ≤ error ν X U D g.left L + error ν X U D g.right R +
        3 * d.C ^ 2 / N ^ d.α := by
  obtain ⟨x, hx⟩ := exists_le_integral (t.finite.add he.1)
  simp only [Pi.add_apply] at hx
  rw [integral_add t.finite he.1] at hx
  have hi := (t.support x).1.trans t.inner
  refine ⟨t.Y x, ⟨hi.trans g.middle_band, (t.support x).2⟩,
    (fee_le hν t.inner (t.support x).1).trans t.budget, ?_⟩
  apply (splice hν hl hr hi ((t.plan x).trans t.inner)).trans
  exact add_le_add le_rfl (hx.trans ((add_le_add t.design he.2).trans
    (budget_le d.constant hm t.budget)))

end Auxiliary

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

open Filter
open scoped ENNReal
open Stress.Fixed.Construction.Mesh.Height.Minimum (measurable_cube)

variable {ν : Channel.State} {n p B : ℕ} {M δ m X C α : ℝ}

variable (β) in
/-- The first power is allowed to be large. Each step compares a
true-spin plan with magnetic observations and two auxiliary panels. -/
structure Bounds (g : Problem n M δ m B) (X : ℝ) (p : ℕ) (α C : ℝ) : Prop where
  initial : ∀ u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n), (Problem.amount β g) X 0 u ≤ ENNReal.ofReal (C * m ^ p)
  step : ∀ i : Fin n, ∀ u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n), ∃ (Ω : Type) (_ : MeasurableSpace Ω),
    Nonempty (Trial β g X i u (ENNReal.ofReal ((m ^ α)⁻¹ / 2)) (ENNReal.ofReal (C / m ^ 2)) Ω)

theorem Bounds.final {g : Problem n M δ m B} (h : Bounds β g X p α C)
    (hB : 0 < B) (hδ : 0 < δ) (hc : 0 < C)
    (hn : ((p + 1 : ℕ) : ℝ) ≤ α * n) (hm : 1 ≤ m) (hα : 2 ≤ m ^ α) :
    (∫⁻ u in Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n), ENNReal.ofReal
      (cmi (White.H (Problem.μ β g) X) (truth g.P) (truth g.J ∪ (g.Y u).read) (truth g.Q))) ≤
        ENNReal.ofReal (9 * C / m) := by
  have hp : 0 < m := by linarith
  refine le_trans ?_ (Shell.decay hc hn hm hα ((Problem.amount β g) X) h.initial ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (Stress.Fixed.Construction.Mesh.Height.Minimum.measurable_cube (Fin n))] with u hu
    exact ENNReal.ofReal_le_ofReal ((Problem.terminal g) X hB hu)
  · intro i u hu
    obtain ⟨Ω, inst, ⟨T⟩⟩ := h.step i u hu
    have ha : ENNReal.ofReal ((m ^ α)⁻¹ / 2) + ENNReal.ofReal ((m ^ α)⁻¹ / 2) =
        ENNReal.ofReal ((m ^ α)⁻¹) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have he : ENNReal.ofReal (C / m ^ 2) + ENNReal.ofReal (C / m ^ 2) +
        ENNReal.ofReal (C / m ^ 2) + ENNReal.ofReal (C / m ^ 2) = ENNReal.ofReal (4 * C / m ^ 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    exact (T.average hB hδ hu).trans_eq (by rw [ha, he])

/-- Geometry and the two numerical powers are fixed before m and
the lattice radius. Both sides of the central cube are covered by
the same estimates. -/
def Input : Prop :=
  ∃ (p : ℕ) (α : ℝ), 0 < α ∧ ∀ n : ℕ, 0 < n → ∀ M : ℝ, 1 ≤ M → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop,
      ∀ (β : ℝ) (ν : Channel.State), Row β ν → (B:ℝ) * Thermal.m β ≤ 1/2 →
      ∀ g : Problem n M δ m B, Bounds β g (boxSum ν B) p α C

theorem average (h : Input) : Detect.Mesh.Root.Block.ShellAverage := by
  obtain ⟨p, α, hα, hs⟩ := h
  obtain ⟨n, hn, hl⟩ := choose_count p hα
  refine ⟨n, hn, ?_⟩
  intro M hM δ hδ ε hε
  obtain ⟨C, hc, hd⟩ := hs n hn M hM δ hδ
  filter_upwards [hd, eventually_ge_atTop (9 * C / ε), eventually_ge_atTop 1,
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop 2)] with m hb he hm ha
  refine ⟨1/2, by norm_num, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with B hg hB β ν hν hmass
  intro y σ q hq L h₁ h₂ P Q J S hp hr hQ hJ hk hS a b d Y hw ht
  let g : Problem n M δ m B :=
    ⟨y,σ,q,hq,L,h₁,h₂,P,Q,J,S,hp,hr,hQ,hJ,hk,hS,a,b,d,Y,hw,ht⟩
  refine ((hg β ν hν hmass g).final hB hδ hc hl hm ha).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (div_le_iff₀ (zero_lt_one.trans_le hm)).mpr
    (((div_le_iff₀ hε).mp he).trans_eq (mul_comm ..))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
end

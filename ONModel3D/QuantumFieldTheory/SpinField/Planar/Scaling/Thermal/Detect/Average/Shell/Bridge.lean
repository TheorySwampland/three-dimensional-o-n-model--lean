module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Corridor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import Mathlib.Tactic.Linarith

/-! Averaged avoidance of the true sets yields the required height
estimate for the two auxiliary panels, in every row. -/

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

namespace Problem
open Scaling.Equator.Window.Ramp.Shell.Problem

variable {ν : Channel.State} {d : Rate} {l n B q : ℕ} {M δ m K C E γ : ℝ}
    {g : Problem n M δ m B} {Ω : Type} [MeasurableSpace Ω]

/-- Either radius unit stays below the correlation length. -/
theorem row_bound (g : Problem n M δ m B) (hν : Row β ν)
    (hmass : (B:ℝ) * Thermal.m β ≤ 1/2) : (g.R:ℝ) * Thermal.m β ≤ 1 := by
  have hR : (g.R:ℝ) ≤ 2 * B := by exact_mod_cast g.unit_ge
  have hβ := Thermal.m_nonneg (Length.in_band hν.band)
  exact (mul_le_mul_of_nonneg_right hR hβ).trans (by linarith only [hmass])

variable (β) in
variable [Coupling β] in
structure Avoids (g : Problem n M δ m B) (hδ : 0 < δ) (i : Fin n) (ν : Channel.State)
    (ρ : ProbabilityMeasure Ω) (A : Ω → Finset Site) (q p : ℕ) (K : ℝ) : Prop where
  measurable : ∀ f : Finset Site → ℝ≥0∞, Measurable fun ω => f (A ω)
  count : ∀ ω, ∃ S : Finset (Site × Site), g.J ∪ A ω = S.biUnion Layer.rect ∧ (S.card : ℝ) ≤ m^q
  avoids : Bridge.Mean β ν ρ (g.corridor hδ i).left.band (g.corridor hδ i).right.band
    (fun ω => g.J ∪ A ω) g.Λ g.R (K / m ^ (Bridge.exponent p (q+2)))

theorem cross_le (a : Bridge.Calibrated E C γ) (d : Rate) (l q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ m : ℝ in atTop, ∀ (β : ℝ) (ν : Channel.State) [Coupling β],
      Row β ν → ∀ {n B : ℕ} {M δ : ℝ} (g : Problem n M δ m B)
      (h : Range d l M δ m), (g.R:ℝ) * Thermal.m β ≤ 1 → 0 < B → 8*m ≤ (B : ℝ) →
      ∀ (i : Fin n) (u : Fin n → ℝ), u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω) (A : Ω → Finset Site),
        (∀ ω, A ω ⊆ g.center i) → (Problem.Avoids β g) h.positive i ν ρ A q (l*d.p+1) K →
      ∀ L R : Panel, L.Fits (g.corridor h.positive i).left.band ((2*m^l)^(32*d.p)) →
        R.Fits (g.corridor h.positive i).right.band ((2*m^l)^(32*d.p)) →
        Disjoint (g.seen (i.val+1) u) L.read → Disjoint (g.seen (i.val+1) u) R.read →
        (∫⁻ ω, ENNReal.ofReal ((Problem.cross β g) (boxSum ν B) i u (A ω) L R) ∂ρ.toMeasure) ≤
          ENNReal.ofReal (1 / m^2) := by
  filter_upwards [Bridge.finite_decay a (l*d.p+1) q 2 hk] with m hdec
  intro β ν _ hν n B M δ g h hmass hb ht i u hu Ω inst ρ A hs w L R hL hR h₁ h₂
  let G := g.corridor h.positive i
  let D := g.seen (i.val+1) u
  let T := (2*m^l)^(32*d.p)
  have hw : 1 / G.width ≤ m := (div_le_div_of_nonneg_left zero_le_one h.positive
    (g.width_bound h.positive i)).trans h.radius
  have hr : 8*m ≤ g.R := ht.trans (Nat.cast_le.mpr g.unit_le)

  have hD := g.limited (k := i.val+1) hu (zero_le_one.trans h.fixed) (zero_le_one.trans h.one)
  have hl : L.support ⊆ g.W :=
    hL.1.trans (sdiff_subset.trans ((ball_mono G.left.two).trans
      ((subset_neighborhood _).trans (g.interior hb))))
  have hr' : R.support ⊆ g.W :=
    hR.1.trans (sdiff_subset.trans ((ball_mono G.right.two).trans
      ((subset_neighborhood _).trans (g.interior hb))))
  have ha (ω : Ω) : A ω ⊆ g.W :=
    (hs ω).trans ((g.center_left h.positive i).trans sdiff_subset)
  have hg (ω : Ω) : g.J ∪ A ω ⊆ g.Λ := (union_subset g.jin (ha ω)).trans g.contains
  have hf (Y : Panel) (hy : Disjoint D Y.read) : Disjoint D.toRight (Bridge.tags Y) := by
    rw [← Bridge.tags_read] at hy
    exact disjoint_left.mpr fun j hj hj' =>
      disjoint_left.mp hy (mem_toRight.mp hj) (mem_image_of_mem _ hj')
  have hq := (Problem.normalize g) hν hb h.cap h.one h.normal
  let F := fun S : Finset Site => (Problem.cross β g) (boxSum ν B) i u S L R
  have hp (ω : Ω) : 0 ≤ F (A ω) :=
    (submodular ((Problem.resamples (β := β) g) hb) (boxSum ν B)).cmi_nonneg_of_disjoint
      (read_disjoint (G.side.mono hL.1 hR.1))
  have hi := plan_integrable ρ ha w.measurable F hp
  have he : (fun ω => cmi (White.H (volumeLaw β g.Λ 0 g.σ) (boxSum ν B))
      L.read (labels (g.J ∪ A ω) D.toRight) R.read) = fun ω => F (A ω) :=
    funext fun ω => ((Problem.cross_eq (β := β) g) _ i u hl hr' (ha ω)).symm

  have hv := hdec β ν hν G hmass hw hr g.σ (T := T) (Row.boxSum_pos hν B) hq
    ρ (fun _ => L) (fun _ => R) (fun _ => D.toRight) (fun ω => g.J ∪ A ω)
    (fun _ => hL) (fun _ => hR) (fun _ => hD.raise h.table)
    (fun _ => hf L h₁) (fun _ => hf R h₂) hg (fun _ => g.panel_local _ _) g.room w.count w.avoids
  change Integrable (fun ω => cmi (White.H (volumeLaw β g.Λ 0 g.σ) (boxSum ν B))
      L.read (labels (g.J ∪ A ω) D.toRight) R.read) ρ.toMeasure →
    (∫ ω, cmi (White.H (volumeLaw β g.Λ 0 g.σ) (boxSum ν B))
      L.read (labels (g.J ∪ A ω) D.toRight) R.read ∂ρ.toMeasure) ≤ 1 / m ^ 2 at hv
  rw [he] at hv
  change (∫⁻ ω, ENNReal.ofReal (F (A ω)) ∂ρ.toMeasure) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  exact ENNReal.ofReal_le_ofReal (hv hi)

end Problem

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report
open Filter
open scoped ENNReal

variable {ν : Channel.State} {d : Rate} {l n B q : ℕ} {M δ m K C E γ α : ℝ}
    {g : Problem n M δ m B} {Ω : Type} [MeasurableSpace Ω]

variable (β) in
variable [Coupling β] in
/-- Candidate region and its sampled true-spin subcollection, together
with the magnetic comparison at a single variable height. -/
structure Mark (g : Problem n M δ m B) (hδ : 0 < δ) (ν : Channel.State)
    (i : Fin n) (u : Fin n → ℝ) (p q : ℕ) (K C α : ℝ)
    (Ω : Type) [MeasurableSpace Ω] where
  ρ : ProbabilityMeasure Ω
  A : Ω → Finset Site
  W : Finset Site
  center : W ⊆ g.center i
  subset : ∀ ω, A ω ⊆ W
  avoids : (Problem.Avoids β g) hδ i ν ρ A q p K
  magnetic : ℝ → ℝ≥0∞
  substitute : ∀ t ∈ Set.Icc (0:ℝ) 1, (∫⁻ ω, gain β g (boxSum ν B) i u t (A ω) ∂ρ.toMeasure) ≤
    magnetic t + ENNReal.ofReal ((m ^ α)⁻¹ / 2) *
      ENNReal.ofReal ((Problem.budget β g) (boxSum ν B) i (Function.update u i t) W)
  integrate : (∫⁻ t in Set.Icc (0:ℝ) 1, magnetic t) ≤
    ENNReal.ofReal ((m ^ α)⁻¹ / 2) * (Problem.amount β g) (boxSum ν B) i.val u + ENNReal.ofReal (C / m ^ 2)

theorem bounds (a : Bridge.Calibrated E C γ) (d : Rate) (l q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ m : ℝ in atTop, ∀ (β : ℝ) (ν : Channel.State) [Coupling β],
      Row β ν → ∀ {n B : ℕ} {M δ : ℝ} (g : Problem n M δ m B)
      (h : Range d l M δ m) {F α : ℝ}, (g.R:ℝ) * Thermal.m β ≤ 1 → 0 < n → 8*m ≤ (B : ℝ) → 2048 * d.C ^ 2 ≤ F →
      (Problem.Setup β g) ν d ((M*m^3)^d.p) (m^l) →
      (∀ i : Fin n, ∀ u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n), ∃ (Ω : Type) (_ : MeasurableSpace Ω),
        Nonempty (Mark β g h.positive ν i u (l*d.p+1) q K F α Ω)) →
      Bounds β g (boxSum ν B) l α F := by
  filter_upwards [Problem.cross_le a d l q hk] with m hcross
  intro β ν _ hν n B M δ g h F α hmass hn ht hc hs hp
  have h1 : 1 ≤ F := by nlinarith [d.constant]
  constructor
  · exact fun u hu => ENNReal.ofReal_le_ofReal ((hs.initial hn hu).trans (h.initial hc))
  intro i u hu
  obtain ⟨Ω, inst, ⟨t⟩⟩ := hp i u hu
  refine ⟨Ω, inst, ⟨⟨t.ρ,t.A,t.avoids.measurable,t.W,t.center,t.subset,
    t.magnetic,t.substitute,t.integrate,?_⟩⟩⟩
  intro x hx
  let v := Function.update u i x
  have hv := update_mem hu i hx
  obtain ⟨L,R,hL,hR,hl,hr,el,er⟩ := hs.auxiliary i hv
  obtain ⟨h₁,h₂⟩ := g.bands h.positive i

  refine ⟨L,R,hL.1.trans h₁,hR.1.trans h₂,ENNReal.ofReal_le_ofReal (el.trans (h.error hc)),
    ENNReal.ofReal_le_ofReal (er.trans (h.error hc)),?_⟩
  exact (hcross β ν hν g h hmass hs.positive ht i v hv t.ρ t.A
    (fun ω => (t.subset ω).trans t.center) t.avoids L R hL hR hl hr).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h1 (sq_nonneg _)))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
end

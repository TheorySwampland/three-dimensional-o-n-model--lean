module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Power
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply finite-volume avoidance to a ramp inside a shell with a
pre-existing true and white record, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge

section

variable {β : ℝ}

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Ramp (Panel Label Ready Rate Gap sites truth)
open Ramp.White (Tag labels)
open Ramp.Shell
open UniqueCFT.Entropy (cmi)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {C D ν K N X T Z : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ U W J A : Finset Site} {B : Finset Ramp.Label} {L R Y : Ramp.Panel}
    {c : Site} {r : ℕ} {g : Ramp.Gap c r ∅} {d : Ramp.Rate}
    {Ω : Type} [MeasurableSpace Ω]

/-- The finite shell can carry old white labels, including
copies of some labels of the new bottom panel. No new displacement
or exchange of the pins is needed. -/
theorem compares (a : Calibrated D C ν) (d : Ramp.Rate) (q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
      Row β μ → ∀ {c : Site} {r : ℕ} {U Λ : Finset Site} (g : Ramp.Gap c r ∅),
      (r:ℝ) * Thermal.m β ≤ 1 → Ramp.Ready d r g.width N → ∀ (σ : SpinConfiguration 2) {X T : ℝ} (B : Finset Ramp.Label),
      0 < X → Ramp.sites B ⊆ U → move c (box (2*r)) ⊆ U → U ⊆ Λ → move c (box (4*r)) ⊆ Λ →
      Limited B.toRight T →
      (T + N^d.p)/X ≤ N^(96*(d.p+1)) / NonGaussian.boxSum μ r →
      N^(96*d.p)/X ≤ N^(96*(d.p+1)) / NonGaussian.boxSum μ r →
      ∀ {Ω : Type} [MeasurableSpace Ω]
        (t : Auxiliary.Plan (volumeLaw β Λ 0 σ) X U B g d N Ω),
      (∀ x, ∃ R : Finset (Site × Site), B.toLeft ∪ t.A x = R.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect ∧
        (R.card : ℝ) ≤ N^q) →
      Mean β μ t.ρ g.left.band g.right.band (fun x => B.toLeft ∪ t.A x) Λ r
        (K / N^(exponent (d.p+1) (q+1))) →
      ∀ (L R : Ramp.Panel), L.Fits g.left.band (N^(96*d.p)) →
      R.Fits g.right.band (N^(96*d.p)) → Disjoint B L.read → Disjoint B R.read →
      Integrable (fun x => Auxiliary.cross (volumeLaw β Λ 0 σ) X U B
        L R (t.Y x) (t.A x)) t.ρ.toMeasure → t.Compares L R := by
  filter_upwards [finite_decay a (d.p+1) q 1 hk,eventually_ge_atTop (8:ℝ)] with N h hn
  intro β μ _ hμ c r U Λ g hmass hg σ X T B hx hB hu hu' hv hT hX hM Ω inst t ho hm L R hl hr h₁ h₂ hi
  obtain ⟨_,hr',hw,_,hb⟩ := ready d g hn hg
  have hN : 0 ≤ N := by linarith only [hn]
  let Z := max (T + N^d.p) (N^(96*d.p))
  have hp : Z / X ≤ N^(96*(d.p+1)) / NonGaussian.boxSum μ r := by
    rcases max_choice (T + N^d.p) (N^(96*d.p)) with he|he
    · exact (congrArg (· / X) he).trans_le hX
    exact (congrArg (· / X) he).trans_le hM
  have ht : t.W ⊆ U := t.inner.trans (g.middle_band.trans ((band_cover g).trans hu))
  have he (x) := auxiliary_cross (volumeLaw β Λ 0 σ) X hB
    (hl.1.trans ((band_cover g.left).trans hu))
    (hr.1.trans ((band_cover g.right).trans hu))
    ((t.support x).1.trans ht) ((t.plan x).trans ht)
  refine ⟨hi,le_trans ?_ hb⟩
  simp_rw [he] at hi ⊢
  have hy (x) : (t.Y x).support ⊆ g.middle := (t.support x).1.trans t.inner
  have hf (x) := bottom_fresh g hl.1 hr.1 (hy x) h₁ h₂
  have hs (x) := bottom_sites hB ((t.support x).1.trans ht) ((t.plan x).trans ht)
  have hz : N^(96*d.p) ≤ Z := le_max_right ..
  have hv' (x) : Limited (B.toRight ∪ tags (t.Y x)) Z :=
    (hT.union (tags_limited (pow_nonneg hN _) (t.support x))).raise (le_max_left ..)
  have hc := h β μ hμ g hmass hw hr' σ hx hp t.ρ (fun _ => L) (fun _ => R)
    (fun x => B.toRight ∪ tags (t.Y x)) (fun x => B.toLeft ∪ t.A x)
    (fun _ => ⟨hl.1,fun j hj => ⟨(hl.2 j hj).1,(hl.2 j hj).2.trans hz⟩⟩)
    (fun _ => ⟨hr.1,fun j hj => ⟨(hr.2 j hj).1,(hr.2 j hj).2.trans hz⟩⟩)
    hv' (fun x => (hf x).1) (fun x => (hf x).2)
    (fun x => (hs x).1.trans hu') (fun x j hj => hu' ((hs x).2 j hj))
    hv ho hm hi
  simpa only [pow_one] using hc

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Geometry

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Geometry

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory
open NonGaussian (twoPoint)

open NonGaussian.Bridge (freeGraph ordinary)
open scoped ENNReal

variable {c : Site} {J U V D Λ : Finset Site} {R r k : ℕ} {L δ P : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable (β) in
variable [Coupling β] in
/-- The spatial conclusion of the occupation-time argument. -/
def Crosses (ν : ProbabilityMeasure (SpinConfiguration 2)) (g : Gap c R D)
    (J V Λ : Finset Site) (r : ℕ) (L δ : ℝ) : Prop :=
  ∀ x y : ↥Λ, x.val ∈ g.left.band → y.val ∈ g.right.band →
    ∃ S : Set (List ↥Λ),
      (∑' a, S.indicator (NonGaussian.Bridge.ordinary (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) 1 x y) a) ≤
        ENNReal.ofReal δ * ENNReal.ofReal (NonGaussian.twoPoint ν (y.val-x.val)) ∧
      ∀ a ∉ S, (∀ i ∈ a, i.val ∉ J) → L ≤ (visited r V a).card

variable [Coupling β] in
theorem mean (hν : Row β ν) (g : Gap c R D)
    (hR : 1 ≤ R) (hr : 0 < r) (hk : 0 < k) (hv : V ⊆ U)
    (ht : move c (box (2*R)) ⊆ Λ) (hδ : 0 ≤ δ)
    (hp : δ + Real.exp (-(L / (k:ℝ)^3 / 2^27)) ≤ P)
    (hc : Crosses β ν g J V Λ r L δ) :
    Bridge.Mean β ν (Geometry.law hk (blocks r k U)) g.left.band g.right.band
      (fun ω => J ∪ observed r V ω) Λ R P := by
  refine Bridge.Mean.of_walk hν (fun _ => (Set.to_countable _).measurableSet) hR
    ((add_nonneg hδ (Real.exp_pos _).le).trans hp) (Bridge.band_cover g.left)
    (Bridge.band_cover g.right) ht ?_
  intro x y hx hy
  obtain ⟨S,he,ha⟩ := hc x y hx hy
  exact (Bridge.Walk.split hν x y S hδ (Real.exp_pos _).le he
    (fun a _ h => clear_le hr hk hv a (ha a h))).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hp) _)

end

section

variable {β : ℝ}

open Filter StatisticalMechanics MeasureTheory


variable {R r : ℕ} {N d ρ γ L : ℝ}
    {c : Site} {J D U V Λ : Finset Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable [Coupling β] in
theorem Size.avoid (a : Size R r N d ρ)
    (hν : Row β ν) (g : Gap c R D)
    (hv : V ⊆ U) (ht : move c (box (2*R)) ⊆ Λ)
    (hl : N^(3-d+γ)/2 ≤ L) {K : ℕ}
    (he : Real.exp (-(N^γ / (2:ℝ)^31)) ≤ 1/N^K)
    (hc : Crosses β ν g J V Λ r L (1/N^K)) :
    Bridge.Mean β ν (Geometry.law a.side_pos (blocks r (side N d) U)) g.left.band g.right.band
      (fun ω => J ∪ observed r V ω) Λ R (2 / N^K) := by
  have hR := (Nat.mul_pos a.positive a.side_pos).trans_le a.block_le
  refine mean hν g hR a.positive a.side_pos hv ht (by have := a.base; positivity) ?_ hc
  have hz := (Real.exp_le_exp.mpr (neg_le_neg (a.exponent hl))).trans he
  exact (add_le_add le_rfl hz).trans_eq (by rw [← add_div,one_add_one_eq_two])

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Geometry
end

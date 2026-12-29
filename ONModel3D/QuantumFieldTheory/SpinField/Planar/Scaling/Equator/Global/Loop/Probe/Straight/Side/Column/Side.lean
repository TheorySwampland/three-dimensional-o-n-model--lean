module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass the four bounded tip measurements to a common frame and
then average, paying twice for each arm scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open Window.Pulse

open UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {P Q : Set ℂ}

open UniqueCFT.Entropy.Sweep.Inner.Far
open UniqueCFT.Entropy.Sweep.Inner.Far.Column

variable {g : UniqueCFT.Entropy.Sweep.Inner.Far.Column} {r e : ℝ}

private def sideSample (g : UniqueCFT.Entropy.Sweep.Inner.Far.Column)
    (r : ℝ) (S : Finset Sweep.Site → ℝ) (ω : Circle × ℂ) :=
  S (sites ω (g.U r ∪ g.B r)) + S (sites ω (g.U r ∪ (g.D r ∪ g.V r))) -
    S (sites ω (g.B r)) - S (sites ω (g.D r ∪ g.V r))

private theorem side_limit (h : Tube.Box S U R) (hv : g.Valid) (r : ℝ) (ω : Circle × ℂ) :
    Tendsto (fun k => g.finiteSide r (U k) (position ω) (R k ∅)) atTop
      (𝓝 (sideSample g r S ω)) := by
  have hw := (g.window_D r).union (hv.window_V r)
  exact (((clip_limit h ((g.window_U r).union (hv.window_B r)) ω).add
    (clip_limit h ((g.window_U r).union hw) ω)).sub (clip_limit h (hv.window_B r) ω)).sub
      (clip_limit h hw ω)

private theorem sample_le (h : Tube.Box S U R) (hv : g.Valid) (hr : r ∈ Icc g.N (2*g.N))
    (hφ : g.φ = g.floorCurve) (hc : Fees g r U R ω e) :
    sideSample g r S ω ≤ 16*e +
      (g.sample r false true S ω + g.sample r false false S ω) +
      (g.sample r true true S ω + g.sample r true false S ω) := by
  have ht (i j : Bool) := Crown.frame_limit h (g.window_branch r i j true) (g.window_disk r i j)
    (g.window_branch r i j false) ω
  have hu (i : Bool) := (ht i true).add (ht i false)
  exact le_of_tendsto_of_tendsto (side_limit h hv r ω) (((hu false).const_add _).add (hu true))
    (finite_side h hv hr hφ hc)

theorem side_average (h : Tube.Box S U R) (hs : StripEntropy S M) (hv : g.Valid)
    (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) (hc : ∀ᵐ ω ∂law, Fees g r U R ω e) :
    sideCost S g r ≤ 16*e + 2 * excess S (g.N/1000) (2*(g.N/1000)) +
      2 * excess S g.ρ (2*g.ρ) := by
  have hw := (g.window_D r).union (hv.window_V r)
  have h₁ := integrable_sites S ((g.window_U r).union (hv.window_B r))
  have h₂ := integrable_sites S ((g.window_U r).union hw)
  have h₃ := integrable_sites S (hv.window_B r)
  have h₄ := integrable_sites S hw
  have h₅ : Integrable (fun _ => 16*e) law := integrable_const _
  have hi (i j : Bool) := g.sample_integrable r i j S
  have hj (i : Bool) := (hi i true).add (hi i false)
  have hm := integral_mono_ae (((h₁.add h₂).sub h₃).sub h₄)
    ((h₅.add (hj false)).add (hj true)) (hc.mono fun _ hω => sample_le h hv hr hφ hω)
  rw [integral_sub' ((h₁.add h₂).sub h₃) h₄,integral_sub' (h₁.add h₂) h₃,
    integral_add' h₁ h₂,integral_add' (h₅.add (hj false)) (hj true),
    integral_add' h₅ (hj false),integral_add' (hi false true) (hi false false),
    integral_add' (hi true true) (hi true false),integral_const,probReal_univ,one_smul] at hm
  simp only [g.sample_mean r _ _ hs.translate,rad,Bool.false_eq_true,↓reduceIte] at hm
  have hb (a : ℝ) (ha : 0 < a) : contact S a (2*a) (2*a) ≤ excess S a (2*a) :=
    contact_le_excess hs.submod hs.translate hs.nonneg a
      (mul_pos two_pos ha).le (mul_pos two_pos ha).le
  refine hm.trans ?_
  linarith only [hb (g.N/1000) (div_pos hv.scale (by norm_num)),hb g.ρ hv.depth_pos]

theorem exists_side_bound (h : Tube.Box S U R) (hs : StripEntropy S M) (hc : 0 ≤ C)
    (hw : ∀ᵐ ω ∂law, Tube.Box.Bound U R ω C d) :
    ∃ E : ℝ, 0 < E ∧ ∀ g : UniqueCFT.Entropy.Sweep.Inner.Far.Column, g.Valid →
      g.φ = g.floorCurve → ∀ r ∈ Icc g.N (2*g.N), sideCost S g r ≤
        E * (g.b^(-(1/8):ℝ) + excess S (g.N/1000) (2*(g.N/1000)) +
          excess S g.ρ (2*g.ρ)) := by
  obtain ⟨F,hF,hb⟩ := exists_fees h hs hc d
  refine ⟨16*F+2,by positivity,fun g hv hφ r hr => ?_⟩
  have hh : ∀ᵐ ω ∂law, Fees g r U R ω (F * g.b ^ (-(1/8):ℝ)) :=
    hw.mono fun ω hω _ _ hp => hb ω hω g hv r hp
  refine (side_average h hs hv hr hφ hh).trans ?_
  have he (a : ℝ) (ha : 0 < a) : 0 ≤ excess S a (2*a) :=
    excess_nonneg hs.submod hs.translate hs.nonneg _ (mul_pos two_pos ha).le
  linarith only [mul_nonneg hF.le (he (g.N/1000) (div_pos hv.scale (by norm_num))),
    mul_nonneg hF.le (he g.ρ hv.depth_pos),Real.rpow_pos_of_pos hv.edge.1 (-(1/8):ℝ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column
end

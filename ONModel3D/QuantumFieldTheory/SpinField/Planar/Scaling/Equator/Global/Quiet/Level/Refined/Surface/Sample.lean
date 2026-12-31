module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Rates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pointwise sequences of finite readings. Neither the list
of regions nor the auxiliary finite cover is prescribed when
choosing a reading at the next scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Surface

open Set Metric Filter MeasureTheory
open Refined.Cell (envelope tile Fine Resolves)
open Refined.Reading (Mesh Detects value)
open Refined.Transverse (Circles)
open Refined.Section (Radials Bound)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H} {x Ω : H}
    {E : Set ℂ} {κ a b r s : ℝ} {n : ℕ} {step v u : ℕ → ℝ}

def Sample (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ a : ℝ) (E : Set ℂ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ),
    Mesh M x Ω κ a D f ∧ (∀ i, Circles (frontier (D i))) ∧ Radials (envelope κ) D a ∧
      Fine (tile (envelope κ) D) (a/8/4) ∧ Resolves (envelope κ) D E ∧ r = Reading.value M x Ω κ a D f E

def Sequence (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ)
    (step : ℕ → ℝ) (E : Set ℂ) (v : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, Sample M x Ω κ (step n) E (v n)

/-- Summable strip costs after the length estimate has been applied. -/
def Budget (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ)
    (step : ℕ → ℝ) (E : Set ℂ) : Prop :=
  ∃ cost : ℕ → ℝ, Summable (fun n => cost n / min (step n) (step (n+1))) ∧
    ∀ᶠ n in atTop, step n ≤ 2*step (n+1) ∧ step (n+1) ≤ 2*step n ∧ 0 ≤ cost n ∧
      Bound M x Ω (envelope κ) E (step n) (step (n+1)) (cost n)

structure State (G : Ground H) (x : H) (s : ℝ) : Prop where
  net : Seamless (planeNet G.net)
  circles : Corner.Circles G
  scale : 0 < s
  actual : Detects (planeNet G.net) x
  vacuum : Detects (planeNet G.net) G.vacuum

variable [TopologicalSpace.SeparableSpace H]

local notation "P" => placed (planeNet G.net) s

theorem adjacent (h : State G x s) (ha : a ≤ 2*b) (hb : b ≤ 2*a)
    (hr : 0 ≤ r) (hc : Bound P x G.vacuum (envelope κ) E a b r)
    {C : ℝ} (he : Refinement.Length E C) {y z : ℝ}
    (hy : Sample P x G.vacuum κ a E y) (hz : Sample P x G.vacuum κ b E z) :
    0 < min a b ∧ |y-z| * min a b ≤ C * Boundary.multiplier 40 40 * r := by
  obtain ⟨ι,hi,hi',D,f,m,hd,hd',hm,hE,rfl⟩ := hy
  obtain ⟨γ,hj,hj',F,g,k,hf,hf',hk,hE',rfl⟩ := hz
  exact ⟨lt_min m.step k.step,Section.compare h.net h.circles h.scale m k hd hf hm hk
    h.actual h.vacuum ha hb hE hE' he hr hd' hf' hc⟩

theorem costs (h : State G x s) (hc : Circles (frontier E))
    (hb : Budget P x G.vacuum κ step E)
    (hu : Sequence P x G.vacuum κ step E u) (hv : Sequence P x G.vacuum κ step E v) :
    Summable (fun n => |u n - v (n+1)|) := by
  obtain ⟨C,_,hC⟩ := Refinement.length_exists hc
  obtain ⟨c,hs,hh⟩ := hb
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (C * Boundary.multiplier 40 40)) ?_
  filter_upwards [hu,(tendsto_add_atTop_nat 1).eventually hv,hh] with n hn hm he
  obtain ⟨hp,hl⟩ := adjacent h he.1 he.2.1 he.2.2.1 he.2.2.2 hC hn hm
  rw [Real.norm_of_nonneg (abs_nonneg _),← mul_div_assoc]
  exact (le_div_iff₀ hp).mpr hl

theorem limit (h : State G x s) (hc : Circles (frontier E))
    (hb : Budget P x G.vacuum κ step E) (hu : Sequence P x G.vacuum κ step E u) :
    ∃ y, Tendsto u atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  simpa only [Real.dist_eq] using costs h hc hb hu hu

theorem agree (h : State G x s) (hc : Circles (frontier E))
    (hb : Budget P x G.vacuum κ step E)
    (hu : Sequence P x G.vacuum κ step E u) (hv : Sequence P x G.vacuum κ step E v)
    {y : ℝ} (hy : Tendsto u atTop (𝓝 y)) : Tendsto v atTop (𝓝 y) := by
  obtain ⟨z,hz⟩ := limit h hc hb hv
  have h₁ := (hy.sub (hz.comp (tendsto_add_atTop_nat 1))).abs
  have h₂ := (costs h hc hb hu hv).tendsto_atTop_zero
  have he : y = z := sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique h₁ h₂))
  exact he.symm ▸ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Surface

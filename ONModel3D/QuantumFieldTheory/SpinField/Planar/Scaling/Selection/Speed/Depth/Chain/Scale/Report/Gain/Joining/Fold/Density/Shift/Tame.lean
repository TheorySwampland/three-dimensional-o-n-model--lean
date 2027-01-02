module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Order
import Mathlib.Tactic.Positivity

/-! Each pair of real tame inputs gives arbitrary exponential precision in the spatial window. The lower bound on the radius is quadratic in the allowed time span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift

open Finset Reference Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (crop display)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Actual.Update.Ring (Step input moment_iff input_two input_le)
open Actual.Update.Power (Form Pair vary_form centralMap applyTo)
open Actual.Reverse (normAt Test Row)
open Fold.Potential (mixed)
open Real (exp)
open scoped Classical Topology

local notation "τ" => StatisticalMechanics.move
local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m M N a : ℕ} {q z : Letters A} {K : Channel (width m) A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ D : ℝ} {u : Site}
open Fold.Potential.Posterior (norm_sum norm_scale)
open Fold.Potential.Posterior.Paid (norm_add)
open Actual.Update.Power (extract weight)
variable {X : Type} [NormedAddCommGroup X] {B : ℝ} {L : ℕ → ℝ} {l : Filter ℕ}
    {R S : ℕ → ℕ} {p : ℕ → ℕ → Letters A}
open Actual.Jet (Tame Panel discount_power following)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Asymptotics
variable {κ : ℝ} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hp : ∀ s i, Lower (p s i) κ}
    {U V : Panel A X S}
    (hν : IsFreeBoundaryState betaChi ν)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (p s i) (p s (i+1)) (display hν).choose)
    (hL : Tendsto L l atTop) (hR : L =o[l] fun s => (R s:ℝ))

def realRow (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hp : ∀ s i, Lower (p s i) κ)
    (U V : Panel A X S) (a d : ℕ) : Reading A X m a :=
  fun s x i _ _ hf hg => difference hc (positive (hp s i) hκ) d (U s x i,V s x i) hf hg

include ht hL hR in
theorem tame (hκ : 0 < κ) (hp : ∀ s i, Lower (p s i) κ)
    (hu : Tame l R p (following p) U) (hv : Tame l R p (following p) V)
    (B : ℝ) (d k : ℕ) (hk : 0 < k) (a : ℕ) (ha : 8 ≤ a) :
    Precise l R p L B k (realRow hc hκ hp U V a d) := by
  obtain ⟨_,_,_,gu⟩ := hu
  obtain ⟨_,_,_,gv⟩ := hv
  have hi : 2 ≤ input d k := (input_two d hk).trans (input_le _ _)
  obtain ⟨b,hb,h₁⟩ := gu (input d k) hi
  obtain ⟨c,hc',h₂⟩ := gv (input d k) hi
  obtain ⟨ρ,hρ,h₃⟩ := priced hν m d k hk (lt_min hb hc') a ha
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.1 h₃
  let γ := 1/((d+1:ℕ):ℝ)
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨C,hC,hu⟩ := h₁ γ hγ
  obtain ⟨D,hD,hv⟩ := h₂ γ hγ
  intro E
  have hs := Fold.Potential.Cell.shrink hL hR B E hρ one_pos (pow_pos (add_pos hC hD) (d+1))
  filter_upwards [hu,hv,ht,Fold.Potential.Cell.near hL hR B,hs,
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hL).eventually_ge_atTop (M₀:ℝ)]
    with s hu hv ht hn hs h₀ x hx i hi M hM u hU hf hg
  have hi' := (hn i hi).1
  have hδ := discount_pos γ ((i:ℤ)-R s)
  have hfu := (hu x hx i hi').field.mono le_rfl (min_le_left b c)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hδ.le)
  have hfv := (hv x hx i hi').field.mono le_rfl (min_le_right b c)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hδ.le)
  have hm : M₀ ≤ M := Nat.cast_le.mp (h₀.trans hM)
  have he := hM₀ M hm hc (positive (hp s i) hκ) (positive (hp s (i+1)) hκ)
    (v := (U s x i,V s x i)) (ht i hi') (mul_pos (add_pos hC hD) hδ) hfu hfv hU hf hg
  unfold γ at he
  rw [mul_pow,discount_power (Nat.succ_pos _),mul_assoc] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le)
    (pow_pos (add_pos hC hD) (d+1)).le).trans (hs i hi M hM))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end

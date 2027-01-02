module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Projected
import Mathlib.Tactic.Positivity

/-! The test is linear and each response of order d is homogeneous of degree d in the background. A single rescaling therefore prices the translated comparison with the full input budget. -/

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

def cropTest (A : Type)
    (hf : τ (width m • u) (box (combine M m)) ⊆ box (combine N m)) :
    Test A (combine M m) →ₗ[ℝ] Test A (combine N m) where
  toFun f := f ∘ crop hf
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

omit [Nonempty A] in
theorem moved_form (s d : ℕ)
    (hf : τ (width m • u) (box (combine M m)) ⊆ box (combine N m)) :
    Form (d+1) (fun v : Fold.Potential.Input A s => moved hc hq d v.1.1 v.2.1 hf) := by
  let p := LinearMap.fst ℝ (Layers A) (Row A s)
  let f := LinearMap.fst ℝ (Pair A s) (Pair A s)
  let g := LinearMap.snd ℝ (Pair A s) (Pair A s)
  exact ((vary_form hc hq N d).pre (p.comp f)).next
    ((cropTest A hf).comp ((centralMap A m M).comp (p.comp g))) (applyTo A m N)

def difference (d : ℕ) (v : Fold.Potential.Input A s)
    (hf : τ (width m • u) (box (combine M m)) ⊆ box (combine N m))
    (hg : τ u (box M) ⊆ box N) : Test A N :=
  fun x => moved hc hq d v.1.1 v.2.1 hf x - mixed hc hq M d v.1.1 v.2.1 (crop hg x)

omit [Nonempty A] in
theorem scale (d : ℕ) (v : Fold.Potential.Input A s) (t : ℝ)
    (hf : τ (width m • u) (box (combine M m)) ⊆ box (combine N m))
    (hg : τ u (box M) ⊆ box N) :
    difference hc hq d (t • v) hf hg = t^(d+1) • difference hc hq d v hf hg := by
  have h₁ := (moved_form hc hq s d hf).scale t v
  have h₂ := (Fold.Potential.mixed_form hc hq s M d).scale t v
  funext x
  unfold difference
  rw [h₁,h₂]
  simp only [Pi.smul_apply,smul_sub]

theorem priced (hν : IsFreeBoundaryState betaChi ν)
    (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) (a : ℕ) (ha : 8 ≤ a) :
    ∃ ρ > (0:ℝ), ∀ᶠ M : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x), (∀ S x, 0 < entries z S x) →
        ∀ {s : ℕ} {v : Fold.Potential.Input A s} {D : ℝ},
        Step ν hc q z (display hν).choose → 0 < D →
        Decays q (input d k) δ D v.1.1 → Decays q (input d k) δ D v.2.1 →
        ∀ {u : Site}, u ∈ box M →
        ∀ hf : τ (width m • u) (box (combine M m)) ⊆ box (combine (a*M) m),
        ∀ hg : τ u (box M) ⊆ box (a*M),
        normAt z k (difference hc hq d v hf hg) ≤ D^(d+1) * exp (-(ρ*M)) := by
  obtain ⟨ρ,hρ,ht⟩ := physical hν m d k hk hd 1 a ha
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [ht] with M ht A _ _ _ _ q z K hc hq hz s v D he hD h₁ h₂ u hu hf hg
  let w := D⁻¹ • v
  have hw : Decays q (input d k) δ 1 w.1.1 := by
    simpa only [w,Prod.smul_fst,abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using h₁.scale D⁻¹
  have hw' : Decays q (input d k) δ 1 w.2.1 := by
    simpa only [w,Prod.smul_fst,Prod.smul_snd,abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using h₂.scale D⁻¹
  have h₃ := (moment_iff hz hk (difference hc hq d w hf hg)).mp (ht hc hq hz he hw hw' hu hf hg)
  have h₄ := scale hc hq d w D hf hg
  rw [show D • w = v from smul_inv_smul₀ hD.ne' _] at h₄
  rw [h₄,Fold.Potential.Posterior.norm_scale z hk,abs_of_pos (pow_pos hD _)]
  exact mul_le_mul_of_nonneg_left h₃ (pow_pos hD _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Polynomial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Result
import Mathlib.Tactic.Linarith

/-! A fourth moment at each fixed report index suffices. The
moving report need only be approximated in second moment after
prediction, with the fixed index allowed to depend on the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open NonGaussian.Harmonic.Pair (axisPoint)
open Plate.Lattice (negative square square_split polynomial polynomial_negative)
open Forecast (domain prediction)
open Root.Visible (Predictable lens gain narrow regular forecast_close expansion)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {η c C D : ℝ} {X : ℕ → Table} {F : Entries}

def Approximate (b : ℕ → Length.Band) (a : ℕ → Spacing) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ (Y : ℕ → Ω → ℝ) (L : ℝ), ∀ᶠ k in atTop,
    Contact.ScalarTest (domain (a k)) (Y k) ∧
    (∫ σ, (prediction (b k) (a k) (Y k) σ)^4 ∂(XY.freeState (b k)).toMeasure) ≤ L^4 ∧
    lpNorm (prediction (b k) (a k) (X k - Y k)) 2 (XY.freeState (b k)).toMeasure ^ 2 ≤ ε

private theorem past {s : Spacing} {Y : Ω → ℝ}
    (hn : ∀ x ∈ neighborhood (Contact.patch s 1 (axisPoint (-1))), x 0 < 0)
    (hy : Contact.ScalarTest (domain s) Y) : negative (behind s Y) := by
  let o := Collision.cell s (axisPoint (-1))
  have hm := hy.transport o
  have hs : ∀ x ∈ neighborhood (move o (domain s)), x 0 < 0 := by
    simpa only [o,domain,Contact.patch,one_smul] using hn
  exact ⟨hm.continuous,move o (domain s),fun x hx => hs x (subset_neighborhood _ hx),hm.support⟩

theorem visible_of_approximate (h : Realization S b a z Q) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hX : Samples b a z X F D) (i j : Fin 3)
    (hY : Approximate b a (fun k => X k i j)) :
    Predictable b a z (fun k => behind (a k) (X k i j)) := by
  classical
  have hn := (hX.unit_bound h.fine i j).mono fun _ ht => ht.1
  obtain ⟨B⟩ := Reflection.of_family hS (Q := Q) ⟨b,a,z,h⟩
  refine ⟨hn,Plate.Lattice.measured.finite_visible (hX.unit_measured h.fine i j) h hS B hn ?_⟩
  intro ε hε
  have he : 0 < ε/10 := by positivity
  obtain ⟨Y,L,hl⟩ := hY _ he
  let V k := prediction (b k) (a k) (Y k)
  have hv : ∀ᶠ k in atTop, Continuous (V k) ∧
      DependsOn (V k) (Forecast.layer (lens (a k)) (3/2) : Set Site) ∧
      (∫ σ, (V k σ)^4 ∂(XY.freeState (b k)).toMeasure) ≤ L^4 := by
    filter_upwards [hl,Tendsto.eventually_le_const (show (0:ℝ) < 1/16 by norm_num) h.fine]
      with k ⟨hw,hv,_⟩ ha
    exact ⟨Contact.project_continuous _ _ hw.continuous,
      (Contact.project_depends _ _ hw.continuous hw.support).mono
        (Finset.coe_subset.mpr (Root.Visible.domain_layer ha)),hv⟩
  obtain ⟨u,R,hy⟩ := narrow h hS hg hη hc hC
  obtain ⟨hr,hk⟩ := regular hy hS hg hη hc hC
  obtain ⟨A,ha⟩ := forecast_close hS hy hg hη hc hC hv he
  let e := Fintype.equivFin ↥A
  let W (p : ↥A) k := behind (a k)
    (Forecast.evaluate hS (lens (a k)) (gain u (z k)) p.val)
  have hp (p : ↥A) : Predictable b a z (W p) := expansion h hS hy hg hη hc hC hr hk p.val
  choose q hq using fun p => (hp p).fit _ he
  refine ⟨_,q ∘ e.symm,?_⟩
  have hneg (p : ↥A) : ∀ᶠ k in atTop, negative (polynomial (a k) (z k) (q p)) :=
    polynomial_negative z _ h.fine
  have hall := eventually_all.mpr fun p => ((hp p).side.and (hneg p)).and (hq p)
  filter_upwards [ha,hall,hn,hX.tests,Contact.negative_patch h.fine,hl]
    with k ⟨p,hp',hq'⟩ h₂ h₃ h₄ h₅ ⟨h₆,_,h₇⟩
  let r : ↥A := ⟨p,hp'⟩
  refine ⟨e r,?_⟩
  rw [Function.comp_apply,e.symm_apply_apply]
  obtain ⟨⟨hw,hz⟩,hd⟩ := h₂ r
  have hv' := past h₅ h₆
  have he' := (square_approx (b k) (a k) h₅ (h₄ i j) h₆).trans h₇
  have hstep := square_split (b k) hv' hw hz
  rw [Root.Visible.preserve _ h₅ h₆ hw] at hstep
  exact (square_split (b k) h₃ hv' hz).trans (by
    linarith only [hd,he',hstep,show square (b k) (behind (a k) (V k) - W r k) ≤
      ε/10 from hq'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
end

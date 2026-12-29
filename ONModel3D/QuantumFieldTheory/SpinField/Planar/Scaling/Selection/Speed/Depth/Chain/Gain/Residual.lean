module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The velocity is averaged in the enlarged reference volume.
Start the magnetic projection there, then return to the scale
of the physical cell for all subsequent prediction estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open Selection.Observation.Estimate
open Stress.Fixed.Construction.Mesh.Root.Block (width)

structure Remainder (ν : State) (α : ℝ) (l : ℕ) (F : Observable) (d : ℝ) : Prop where
  continuous : Continuous F
  support : DependsOn F (box l : Set Site)
  mean : (∫ σ, |F σ| ∂(freeCube (reference l)).toMeasure) ≤ d
  predict : ∀ R, reference l ≤ R → prediction F R ≤ d * Single.price ν α l R

variable {ν : State} {α C K A B ε d M γ : ℝ} {ψ : RealTest}
    {l R : ℕ} {X Y : Fin 2 → Observable}

private theorem resize (g : Growth ν α C) (hl : 1 ≤ l) (hr : reference l ≤ R) :
    Single.price ν α (reference l) R ≤ 15*C * Single.price ν α l R := by
  have h₀ : l ≤ reference l := by unfold reference width; omega
  have h₁ : (reference l:ℝ)/l ≤ 15 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hl)]
    exact_mod_cast (show reference l ≤ 15*l by unfold reference width; omega)
  have h₂ := (Single.price_lower g hl h₀).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ g.constant_pos.le)
      (Single.price_pos g.free α hl (hl.trans h₀)).le)
  rw [← Single.price_mul g.free α l (hl.trans h₀),mul_comm 15 C,← mul_assoc]
  exact le_mul_of_one_le_left
    (Single.price_pos g.free α (hl.trans h₀) (hl.trans (h₀.trans hr))).le h₂

private theorem residual_mean (hx : VectorTest (box l) X) (hy : VectorTest (box l) Y)
    (hb : ∀ i σ, |Y i σ| ≤ 1)
    (hX : ∀ i, (∫ σ, |X i σ| ∂(freeCube (reference l)).toMeasure) ≤ d)
    (hγ : |γ| ≤ M*d) (i : Fin 2) :
    (∫ σ, |(X i - γ • Y i) σ| ∂(freeCube (reference l)).toMeasure) ≤ (1+M)*d := by
  let π := freeCube (reference l)
  have hi := (IsBoundedObservable.of_continuous (hx.continuous i)).integrable π
  have hj := (IsBoundedObservable.of_continuous (hy.continuous i)).integrable π
  refine (integral_mono (hi.sub (hj.const_mul γ)).abs
    (hi.abs.add (integrable_const (M*d))) (fun σ => ?_)).trans ?_
  · refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    change |γ * Y i σ| ≤ M*d
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _ _)).trans hγ
  rw [integral_add' hi.abs (integrable_const _),integral_const,probReal_univ,one_smul]
  exact (add_le_add (hX i) le_rfl).trans_eq (by ring)

theorem split_velocity (r : Rates ν K A B) (g : Growth ν α C)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (he : 0 < ε) :
    ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀, ∃ δ M : ℝ, 0 < δ ∧ 1 ≤ M ∧
      ∀ {l : ℕ}, 1 ≤ l → ∀ Y : Fin 2 → Observable,
        VectorTest (box l) Y → (∀ j σ, |Y j σ| ≤ 1) →
        (∫ σ, |Y 0 σ - ε * Real.sin (t *
          Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ) 0 σ)| ∂ν.toMeasure) ≤ δ →
        ∀ X : Fin 2 → Observable, VectorTest (box l) X → ∀ d ≥ (0:ℝ),
          (∀ i, (∫ σ, |X i σ| ∂(freeCube (reference l)).toMeasure) ≤ d) →
          ∃ γ, |γ| ≤ M*d ∧ ∀ i, Remainder ν α l (X i - γ • Y i) (M*d) := by
  obtain ⟨U,hU,hu⟩ := Single.prediction_bound g
  obtain ⟨t₀,ht₀,h⟩ := marker_charge r g hu h₀ hn he
  refine ⟨t₀,ht₀,fun t ht => ?_⟩
  obtain ⟨δ,a,hδ,ha,hcal⟩ := h t ht
  let M := max (1+U/a) ((U+U/a*U)*(15*C))
  have hm : 1+U/a ≤ M := le_max_left _ _
  refine ⟨δ,M,hδ,(le_add_of_nonneg_right (div_pos hU ha).le).trans hm,?_⟩
  intro L hl Y hy hb hnear X hx d hd hX
  have hr : L ≤ reference L := by unfold reference width; omega
  have ht := hl.trans hr
  obtain ⟨b,hb',hY⟩ := hcal L (reference L) hl hr
    (by unfold reference width; omega) Y hy hb hnear
  have enlarge {V : Fin 2 → Observable} (h : VectorTest (box L) V) :
      VectorTest (box (reference L)) V := ⟨h.toColors,h.continuous,fun j =>
    (h.support j).mono (Finset.coe_subset.mpr (Cut.box_subset hr))⟩
  have hf i := IsBoundedObservable.of_continuous (hx.continuous i)
  obtain ⟨γ,hγ,hres⟩ := signed_charge g ht hU hu (enlarge hx) (enlarge hy) ha hb' hY hd
    (fun i => (prediction_le_integral ht (hf i).1 ((hf i).integrable _)).trans (hX i))
  refine ⟨γ,hγ.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left zero_le_one).trans hm) hd),fun i => ?_⟩
  have hv := hx.sub hy γ
  refine ⟨hv.continuous i,hv.support i,(residual_mean hx hy hb hX hγ i).trans
    (mul_le_mul_of_nonneg_right hm hd),fun R hR => ?_⟩
  refine (hres R hR i).trans ?_
  have hprice := Single.price_pos g.free α hl (ht.trans hR)
  refine (mul_le_mul_of_nonneg_left (resize g hl hR) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) hprice.le)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end

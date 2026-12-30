module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Proxy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Erase.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Stair
import Mathlib.Tactic.Linarith

/-! Two local models for a calibrated letter. The
projection alone is sufficient at the two ends of the trail. At
the inner switch retain the true law of both marker bits and erase
the projection with its prescribed probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory NonGaussian Critical StatisticalMechanics
open Recovery.Letter
open Piece (Row Heights)
open Quantize (Plan)
open Recovery.Layer.Match.Stair (Interior)
open Recovery.Layer.Match.Draw (variation)
open UniqueCFT.Report (Law)
open Lookup.Single (Near)
open Degrade (Alphabet)
open Ladder.Path (Alike)

variable {q r l : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {m b ε τ d ξ : ℝ}
    {H A : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H] [Fintype A]
    {P : Plan H (volume : Measure (Heights q))} {ψ : RealTest}
    {f : Row q r → RealTest} {R : Piece.Vector q r → Law (Alphabet P r)}
    {e : Tag.Gain} {U : Sensor (Alphabet P r × Tag.Bits) 0 l}

def bits (V : Sensor (A × Tag.Bits) 0 l) : Sensor Tag.Bits 0 l where
  read σ i := Tag.marginal (V.read σ i)
  measurable i b := Finset.measurable_sum _ fun a _ => V.measurable i (a,b)
  support i b _ _ h := Finset.sum_congr rfl fun a _ => V.support i (a,b) h

private theorem two (e : Tag.Gain) (p p' a a' : Law A) :
    variation (e.mix p a) (e.mix p' a') ≤ variation p p' + variation a a' := by
  unfold variation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [Tag.Gain.mix,add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  have he : e.val ≤ 1 := by linarith only [e.lt]
  rw [abs_mul,abs_mul,abs_of_pos e.pos,abs_of_nonneg (sub_nonneg.mpr he),add_comm]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) he)
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ e.pos.le))

theorem erased (h : Sample ν P m b f R l) (hR : ∀ a, Continuous fun x => (R x).mass a)
    (hb : variation (R 0) (Piece.rule P r m 0) ≤ b)
    (hu : ∀ σ i, ∃ u, U.read σ i = e.response (R 0) (R (Bump.raw ν 0 l f i σ)) ξ u) :
    Near (b+b) U ((Erase.reader P e ν l r m).pair (bits U)) := by
  intro μ i hi
  let Z := Bump.reader ν 0 l f R hR
  let Y := Draw.grid P ν 0 l r m
  have hv := (Z.distance_test Y i).integrable μ.toMeasure
  refine (integral_mono ((U.distance_test _ i).integrable μ.toMeasure)
    ((integrable_const b).add hv) (fun σ => ?_)).trans ?_
  · obtain ⟨u,hx⟩ := hu σ i
    change variation (U.read σ i) ((e.mix (Piece.rule P r m 0) (Y.read σ i)).pair
      (Tag.marginal (U.read σ i))) ≤ b + Z.distance Y i σ
    rw [hx,Tag.marginal_response,Tag.Gain.response]
    refine (Tag.distance_pair _ _ _ _).trans ?_
    simp only [sub_self,abs_zero,Finset.sum_const_zero,add_zero]
    exact (two e _ _ _ _).trans (add_le_add hb le_rfl)
  rw [integral_add' (integrable_const _) hv,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl (h hi)

theorem calibrated {S : LatticeFamily} (hS : IsRawField S) (hψ : Interior ψ)
    (h : Tag.Fits ν ε f R e d) (hs : Samples ν P m b f R) (hl : Sample ν P m b f R l)
    (hu : Near τ U (Tag.ideal ν ψ f R h.continuous e ξ l)) :
    Alike (τ+(4*e.val+b)) U (Draw.grid P ν 0 l r m) ∧
      ∃ Q : Sensor Tag.Bits 0 l, Near (τ+(b+b)) U ((Erase.reader P e ν l r m).pair Q) := by
  let V := Tag.ideal ν ψ f R h.continuous e ξ l
  have hx (σ i) : ∃ u, V.read σ i = e.response (R 0) (R (Bump.raw ν 0 l f i σ)) ξ u := by
    obtain ⟨_,_,hf⟩ := h.shape
    unfold V
    rw [Tag.ideal_read _ _ _ _ _ _ _ hS hψ h.zero,Bump.raw_eq ν hS hf h.coarse h.fine]
    exact ⟨_,rfl⟩
  have hv : Near (4*e.val+b) V
      ((Draw.grid P ν 0 l r m).pair (Sensor.noise (e.law 0 0) 0 l)) :=
    fun hi => response hl h.continuous hx hi
  exact ⟨Path.alike_noise (Survey.triangle hu hv),bits V,
    Survey.triangle hu (erased hl h.continuous hs.blank hx)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Small

/-! The cost of testing a lower order forward residual absorbs only half of its exponential decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

namespace Center

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)


open Chain.Scale.Report.Gain.Carrier.Feedback (layer_norm)

omit [Nonempty A] in
theorem law_bound {p : Letters A} (hp : ∀ S x, 0 < entries p S x) {X : Hilbert p}
    {d C : ℝ} (hk : 1 ≤ k) (hd : 0 < d) (h : Source.Bound p k d C X) :
    |(Hilbert.sample p hp).law X| ≤ C := by
  obtain ⟨V,hV,rfl⟩ := h
  refine (Hilbert.law_bound p hp _).trans ((tsum_of_norm_bounded hV.summable.hasSum
    (fun j => ?_)).trans hV.bound)
  exact (layer_norm hk j).trans (le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_exp (by positivity)))

include h in
theorem residual_base (n : ℕ) :
    Small l R K q (fun s x i ht => (Hilbert.sample (q s (i+1)) (positive (hq s (i+1)) hκ)).law
      (residual hc hκ hq hh Y F V T s x i ht n)) := by
  obtain ⟨d,hd,c,hc',C,hC,hv⟩ := h.error n 2 le_rfl
  refine ⟨c,hc',C,hC,?_⟩
  filter_upwards [hv] with s hv x hx i hi hr ht
  exact law_bound _ (by omega) hd (hv x hx i hi hr ht)

include b h

theorem residual_row (j n : ℕ) :
    Small l R K q (fun s x i ht => F s x j (i+1)
      (observe (positive (hq s (i+1)) hκ) (S s) (residual hc hκ hq hh Y F V T s x i ht n))) := by
  obtain ⟨k,a,hk,hf⟩ := priced b j
  obtain ⟨d,hd,c,hc',C,hC,hv⟩ := h.error n k hk
  obtain ⟨B,hB,hf⟩ := hf _ (half_pos hc')
  have hp := price_pos a (half_pos hd)
  have hb := Source.factor_pos hd
  refine ⟨c/2,half_pos hc',B * (price a (d/2) * (Source.factor d*C)),by positivity,?_⟩
  filter_upwards [hf,hv] with s hf hv x hx i hi hr ht
  refine (observe_bound _ (hf x hx (i+1) hi) (mul_pos hB (discount_pos _ _)).le
    (by omega) hd (hv x hx i hi hr ht)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (absorb_discount hc' i (R s) hi)
    (show 0 ≤ B * (price a (d/2) * (Source.factor d*C)) by positivity))
  exact le_of_eq (by ring)

theorem residual_mean (n : ℕ) :
    Small l R K q (fun s x i ht => mean (positive (hq s (i+1)) hκ)
      (fun j => F s x j (i+1)) (residual hc hκ hq hh Y F V T s x i ht) n) :=
  (residual_base h n).add (Small.sum (J := range n) (U := fun j s x i ht =>
    F s x j (i+1) (observe (positive (hq s (i+1)) hκ) (S s)
      (residual hc hκ hq hh Y F V T s x i ht (n-(j+1))))) fun j _ =>
        residual_row b h j (n-(j+1)))

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

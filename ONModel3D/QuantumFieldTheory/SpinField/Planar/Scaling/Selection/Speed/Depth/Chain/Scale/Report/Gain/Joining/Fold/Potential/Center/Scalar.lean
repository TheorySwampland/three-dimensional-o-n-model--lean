module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Cost

/-! The moving mean is a finite convolution whose terms share the prescribed time weight. -/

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


theorem split_weight (γ : ℝ) (i : ℤ) : discount (γ/2) i * discount (γ/2) i = discount γ i := by
  rw [discount,discount,← Real.exp_add]
  congr 1
  ring

include b h

theorem pair_bound (n j : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s,
      |F s x j i (observe (positive (hq s i) hκ) (S s) (V s x n i))| ≤
        C * discount γ (i-R s) := by
  obtain ⟨k,a,hk,hf⟩ := priced b j
  obtain ⟨B,hB,hf⟩ := hf _ (half_pos hγ)
  obtain ⟨d,hd,hv⟩ := h.forward n k hk
  obtain ⟨D,hD,hv⟩ := hv _ (half_pos hγ)
  have hp := price_pos a (half_pos hd)
  have hc' := Source.factor_pos hd
  refine ⟨B * (price a (d/2) * (Source.factor d * D)),by positivity,?_⟩
  filter_upwards [hf,hv] with s hf hv x hx i hi
  refine (observe_bound (positive (hq s i) hκ) (hf x hx i hi)
    (mul_pos hB (discount_pos _ _)).le (by omega) hd (hv x hx i hi)).trans_eq ?_
  rw [← split_weight γ]
  ring

theorem scalar_bound (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s,
      |scalar hκ hq F V s x n i| ≤ C * discount γ (i-R s) := by
  choose C hC hb using fun j => pair_bound b h (n-(j+1)) j hγ
  refine ⟨(∑ j ∈ range n, C j)+1,add_pos_of_nonneg_of_pos
    (sum_nonneg fun j _ => (hC j).le) one_pos,?_⟩
  filter_upwards [h.equations n,(eventually_all_finset (range n)).mpr fun j _ => hb j]
    with s he hb x hx i hi
  have hz : (Hilbert.sample (q s i) (positive (hq s i) hκ)).law (V s x n i) = 0 :=
    ((he x).1 i hi).2
  rw [scalar,mean,hz,zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [add_mul,one_mul,sum_mul]
  exact (sum_le_sum fun j hj => hb j hj x hx i hi).trans
    (le_add_of_nonneg_right (discount_pos _ _).le)

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

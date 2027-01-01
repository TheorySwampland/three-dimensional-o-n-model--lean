module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Target

/-! On the fixed physical column, obtain one common spatial budget for the complete finite posterior and its linear term. -/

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

namespace Cell

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)

open Actual.Jet (next_weight point)
open Actual.Update.Ring (Step)
open Center (corrected)

variable (he : Screen ν η) (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)


include b h

theorem tame_input (n : ℕ) :
    Tame l R q (following q) (input hκ hq (corrected hκ hq F V) T n) := by
  obtain ⟨j,t,hj,hb'⟩ := h.backward n
  refine ⟨j,t,hj,fun k hk => ?_⟩
  obtain ⟨d,hd,hf⟩ := Center.spatial b h n k hk
  refine ⟨d/2,half_pos hd,fun γ hγ => ?_⟩
  obtain ⟨B,hB,hb'⟩ := hb' γ hγ
  obtain ⟨C,hC,hf⟩ := hf γ hγ
  have hp := Source.factor_pos hd
  refine ⟨Source.factor d*C+B*exp γ,by positivity,?_⟩
  filter_upwards [hb',hf] with s hb' hf x hx i hi
  have h₀ := (hf x hx i hi.le).canonical (positive (hq s i) hκ) (by omega) hd
  have h₁ := hb' x hx (i+1) hi
  rw [add_mul]
  refine ⟨h₀.mono (by omega) le_rfl ?_,
    h₁.mono (mul_pos hB (discount_pos _ _)).le le_rfl le_rfl ?_⟩
  · rw [← mul_assoc]
    exact le_add_of_nonneg_right (mul_pos (mul_pos hB (Real.exp_pos _)) (discount_pos _ _)).le
  refine (mul_le_mul_of_nonneg_left (next_weight hγ.le i (R s)) hB.le).trans ?_
  rw [← mul_assoc]
  exact le_add_of_nonneg_left (mul_pos (mul_pos hp hC) (discount_pos _ _)).le

include he ht

theorem budget (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s,
      Decays (q s (i+1)) k d (C*discount γ (i-R s))
        (Update.Field.increment (primary hc (positive (hq s i) hκ)
          (point hκ (hq s) (corrected hκ hq F V s x) (T s x) i) n)) ∧
      Decays (q s (i+1)) k d (C*discount γ (i-R s))
        (Update.Field.increment (rows hκ hq hc Y F (corrected hκ hq F V) T s x n i)) := by
  have hp := tame (tame_input b h n) (tame_input b h n) he ht
    (fun s i => positive (hq s i) hκ) (fun s i => positive (hq s (i+1)) hκ) 0
  have hf := finite_tame hκ hq he ht (n := n) (fun j _ => (b.stage j).tame b.built)
    (fun j _ => tame_input b h j)
  obtain ⟨_,_,_,hp⟩ := hp
  obtain ⟨_,_,_,hf⟩ := hf
  obtain ⟨d,hd,hp⟩ := hp k hk
  obtain ⟨e,he,hf⟩ := hf k hk
  refine ⟨min d e,lt_min hd he,fun γ hγ => ?_⟩
  obtain ⟨C,hC,hp⟩ := hp γ hγ
  obtain ⟨B,hB,hf⟩ := hf γ hγ
  refine ⟨C+B,add_pos hC hB,?_⟩
  filter_upwards [hp,hf] with s hp hf x hx i hi
  rw [add_mul]
  exact ⟨(hp x hx i hi).field.mono le_rfl (min_le_left _ _)
    (le_add_of_nonneg_right (mul_pos hB (discount_pos _ _)).le),
    (hf x hx i hi).field.mono le_rfl (min_le_right _ _)
      (le_add_of_nonneg_left (mul_pos hC (discount_pos _ _)).le)⟩

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

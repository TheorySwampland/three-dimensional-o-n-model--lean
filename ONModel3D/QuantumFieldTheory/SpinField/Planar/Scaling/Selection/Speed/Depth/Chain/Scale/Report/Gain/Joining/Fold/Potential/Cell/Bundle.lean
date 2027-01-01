module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Kernel

/-! On the whole physical interval choose a single spatial budget through any finite order of the centered insertion. -/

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


open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open WordJet (Direction)
open Center (observe)
open Posterior (Envelope)
open Chain.Scale.Report.Gain.Carrier (canon)

def value (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (V : Fields X q)
    (s : ℕ) (x : X) (i N : ℕ) (y : Word A N) : Direction :=
  PowerSeries.mk fun j => observe (positive (hq s i) hκ) N (V s x j i) y

def block (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (V : Fields X q)
    (s : ℕ) (x : X) (i m M : ℕ) :=
  children m M (fun j => canon (positive (hq s i) hκ) (V s x j i))

include b h in
theorem spatial (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      ∀ i ≤ 2*R s, ∀ j ≤ n, Source.Bound (q s i) k d (C*discount γ (i-R s))
        (corrected hκ hq F V s x j i) := by
  induction n with
  | zero =>
    obtain ⟨d,hd,hb⟩ := Center.spatial b h 0 k hk
    refine ⟨d,hd,fun γ hγ => ?_⟩
    obtain ⟨C,hC,hb⟩ := hb γ hγ
    refine ⟨C,hC,?_⟩
    filter_upwards [hb] with s he x hx i hi j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact he x hx i hi
  | succ n ih =>
    obtain ⟨d,hd,h₀⟩ := ih
    obtain ⟨e,he,h₁⟩ := Center.spatial b h (n+1) k hk
    refine ⟨min d e,lt_min hd he,fun γ hγ => ?_⟩
    obtain ⟨C,hC,h₀⟩ := h₀ γ hγ
    obtain ⟨B,hB,h₁⟩ := h₁ γ hγ
    refine ⟨C+B,add_pos hC hB,?_⟩
    filter_upwards [h₀,h₁] with s hp hq' x hx i hi j hj
    rw [add_mul]
    rcases hj.eq_or_lt with rfl|hj
    · exact (hq' x hx i hi).mono le_rfl (min_le_right ..)
        (le_add_of_nonneg_left (mul_pos hC (discount_pos ..)).le)
    exact (hp x hx i hi j (Nat.le_of_lt_succ hj)).mono le_rfl (min_le_left ..)
      (le_add_of_nonneg_right (mul_pos hB (discount_pos ..)).le)

include b h in
theorem bundle (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      ∀ i ≤ 2*R s, ∀ M : ℕ,
      Posterior.Envelope (q s i) n (2*k) (C*discount γ (i-R s))
        (value hκ hq (corrected hκ hq F V) s x i M) ∧
      Posterior.Envelope (q s i) n (2*k) (C*discount γ (i-R s))
        (block hκ hq (corrected hκ hq F V) s x i m M) ∧
      ∀ N : ℕ, ∀ hm : M ≤ N,
        Posterior.Envelope (q s i) n (2*k) (C*discount γ (i-R s)*exp (-(d*M)))
          (block hκ hq (corrected hκ hq F V) s x i m N -
            Posterior.crop (Update.Ring.combine_mono m hm)
              (block hκ hq (corrected hκ hq F V) s x i m M)) := by
  obtain ⟨d,hd,hb⟩ := spatial b h n k hk
  refine ⟨d/2,half_pos hd,fun γ hγ => ?_⟩
  obtain ⟨C,hC,hb⟩ := hb γ hγ
  let B := ((box m).card:ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have ha := Source.factor_pos hd
  refine ⟨C+B*C+B*(2*Source.factor d*C),by positivity,?_⟩
  filter_upwards [hb] with s he x hx i hi M
  have hv := he x hx i hi
  have hw := discount_pos γ ((i:ℤ)-R s)
  refine ⟨fun j hj => ?_,fun j hj => ?_,fun N hm j hj => ?_⟩
  · simp only [value,PowerSeries.coeff_mk]
    refine (observe_bound _ (by omega : 1 ≤ 2*k) (field_bound (by omega) hd (hv j hj)) M).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) hw.le
  · simp only [block,children_apply]
    refine (central_bound _ (hh s i) (by omega) hd (hv j hj) m M).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by change B*C ≤ _; linarith [show 0 ≤ B*(2*Source.factor d*C) by positivity]) hw.le
  simp only [block,children_apply,Pi.sub_apply,Posterior.crop,Function.comp_apply,map_sub]
  refine (central_tail _ (hh s i) (by omega) hd (hv j hj) m hm).trans ?_
  change B*(2*Source.factor d*(C*_)*_) ≤ _
  rw [← mul_assoc (2*Source.factor d),← mul_assoc B,← mul_assoc B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) hw.le) (Real.exp_pos _).le

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

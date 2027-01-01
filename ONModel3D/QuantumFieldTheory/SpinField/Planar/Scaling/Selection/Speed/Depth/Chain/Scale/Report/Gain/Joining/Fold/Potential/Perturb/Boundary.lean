module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Forcing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Boundary
import Mathlib.Tactic.Positivity

/-! Uniformly bound the source residual of the complete truncated marked solution before quotienting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Jet (Run layers Solve Law Fields Laws Solvers factor assemble_forward assemble_backward
  factor_pos factor_le tilt fade maximum maximum_pos following Tame input next_weight)
open Filter Finset Reference MeasureTheory NonGaussian
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}

open Actual.Polynomial (Converges residual)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
    (z : Jet.Series l R β hc hκ hq hh D hN hs u w₀ r Y F)
    (b : Column l R β hc hκ hq hh D hN hs ξ Y F V T)

include b in
theorem field_converges (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s,
      Converges (q s i) (Jet.layers hκ (hq s) (V s x) n i) (V s x n i) := by
  obtain ⟨d,hd,hf⟩ := b.forward n 2 le_rfl
  obtain ⟨_,_,hf⟩ := hf 1 one_pos
  filter_upwards [hf] with s hf x hx i hi
  exact Converges.field (positive (hq s i) hκ) (hf x hx i hi) hd

include z b

theorem source_converges (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)
    (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s,
      let W := (source hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) n i).1
      Converges (q s (i+1)) W (summed (q s (i+1)) W) := by
  obtain ⟨_,_,_,h⟩ := forcing_tame (n := n) (Y := Y) (F := F) (Z := V) (D := T)
    hκ hq hr he ht (fun i _ => (z.stage i).tame z.built) (fun i _ => b.tame i)
  obtain ⟨d,hd,h⟩ := h 2 le_rfl
  obtain ⟨_,_,h⟩ := h 1 one_pos
  filter_upwards [h] with s h x hx i hi
  exact Converges.layers hd (h _ hx i hi).field

theorem boundary (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)
    (M : ℕ) (hM : 0 < M) (k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i < 2*R s, R s ≤ 2*i →
      ∀ ht : K.push (q s i) = q s (i+1),
      Source.Bound (q s (i+1)) k d (C*exp (-(c*R s)))
        (residual (hh s i) (positive (hq s i) hκ) ht
          (Polynomial.field hκ (hq s) (V s x) M t i) (Polynomial.field hκ (hq s) (V s x) M t (i+1))
          (column hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) i M t).1) := by
  let _ : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  choose d hd c hc' C hC hbound using fun n : Fin M => b.error n.val k hk
  obtain ⟨a,_,ha⟩ := exists_min_image univ d univ_nonempty
  obtain ⟨b₀,_,hb⟩ := exists_min_image univ c univ_nonempty
  refine ⟨d a,hd a,c b₀,hc' b₀,∑ n, C n,sum_pos (fun n _ => hC n) univ_nonempty,?_⟩
  have h₀ := eventually_all.mpr fun n : Fin M =>
    ((field_converges b n.val).and (source_converges z b hr he ht n.val)).and (hbound n)
  filter_upwards [h₀] with s h₀ x hx t ht i hi hii hv
  rw [residual_eq hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) (hh s i) hv
    (fun n hn => ⟨(h₀ ⟨n,hn⟩).1.1 x hx i hi.le,(h₀ ⟨n,hn⟩).1.1 x hx (i+1) hi,
      (h₀ ⟨n,hn⟩).1.2 x hx i hi⟩),sum_mul]
  refine Source.Bound.sum (by omega) (hd a) fun n hn => ?_
  have hu := ((h₀ n).2 x hx i hi hii hv).scale (t^(n.val+1))
  refine hu.mono le_rfl (ha n hn) ?_
  rw [abs_of_nonneg (pow_nonneg ht.1 _)]
  have h₁ := mul_pos (hC n) (Real.exp_pos (-(c n*R s)))
  exact (mul_le_of_le_one_left h₁.le (pow_le_one₀ ht.1 ht.2)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (hb n hn) (Nat.cast_nonneg _)))) (hC n).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Limit

/-! The centered sum of the finite predictions is the actual next column to exponential accuracy on the same time interval. -/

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


def whole (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (Y : Fields X q) (F : Laws A X S) (V : Fields X q) (T : Laws A X S)
    (s : ℕ) (x : X) (i n : ℕ) :=
  summed (q s (i+1)) (Update.Field.increment (rows hκ hq hc Y F V T s x n i))

def normalized (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (Y : Fields X q) (F : Laws A X S) (V : Fields X q) (T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ) :=
  Center.adjust (positive (hq s (i+1)) hκ) (fun j => F s x j (i+1)) (whole hκ hq hc Y F V T s x i)

include b h he ht

theorem difference (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s,
    ∀ ht : K.push (q s i) = q s (i+1), ∃ c : ℝ,
      whole hκ hq hc Y F (corrected hκ hq F V) T s x i n =
        Center.predict hc hκ hq hh Y F (corrected hκ hq F V) T s x i ht n -
          c • (Hilbert.tests (q s (i+1))).one := by
  obtain ⟨d,hd,hb⟩ := budget b h he ht n 2 le_rfl
  obtain ⟨C,_,hb⟩ := hb 1 one_pos
  filter_upwards [hb] with s hb x hx i hi hs
  obtain ⟨h₁,h₂⟩ := hb x hx i hi
  unfold Center.predict
  rw [← secondary_eq]
  exact scalar hc (positive (hq s i) hκ) (hh s i) (positive (hq s (i+1)) hκ)
    hs _ _ _ n rfl hd h₁ h₂

theorem equality (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s,
    ∀ ht : K.push (q s i) = q s (i+1),
      normalized hκ hq hc Y F (corrected hκ hq F V) T s x i n =
        Center.target hc hκ hq hh Y F V T s x i ht n := by
  filter_upwards [(eventually_all_finset (range (n+1))).mpr fun j _ => difference b h he ht j,
    (eventually_all_finset (range n)).mpr fun j _ => Center.row_zero b j] with s hb hz x hx i hi hp
  exact Center.independent _ _ (fun j hj => hz j (mem_range.mpr hj) x (i+1) hi)
    (fun j hj => hb j (mem_range_succ_iff.mpr hj) x hx i hi hp)

theorem error (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, R s ≤ 2*i →
      Source.Bound (q s (i+1)) k d (C*exp (-(c*R s)))
        (corrected hκ hq F V s x n (i+1) -
          normalized hκ hq hc Y F (corrected hκ hq F V) T s x i n) := by
  obtain ⟨d,hd,c,hc',C,hC,hf⟩ := Center.forward b h n k hk
  refine ⟨d,hd,c,hc',C,hC,?_⟩
  filter_upwards [ht,equality b h he ht n,hf] with s ht ha hf x hx i hi hr
  rw [ha x hx i hi (ht i hi).push]
  exact hf x hx i hi hr _

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

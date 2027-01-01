module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Posterior

/-! Identify the posterior used in the joint experiment and remove its spatially constant power series. -/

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


open Asymptotics WordJet
open Actual.Ancestor (reverseStep)
open Recovery.Layer.Band.Tree (combine)
open Meet.Taylor (table kernel)
open Recovery.Letter (Word)
open PowerSeries (coeff)

def predicted (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (Y V : Fields X q) (s : ℕ) (x : X) (i M : ℕ) :=
  reverseStep (table (q s i) (positive (hq s i) hκ) (box (combine M m)))
    (kernel (Meet.Terminal.support hc M)) (Actual.Ancestor.Marginal.weight
      (layers hκ (hq s) (Y s x) · i) (combine M m)) (block hκ hq V s x i m M)

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem predicted_coeff (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (Y : Fields X q) (F : Laws A X S) (V : Fields X q) (T : Laws A X S)
    (s : ℕ) (x : X) (i M n : ℕ) (z : Word A M) :
    coeff n (predicted hκ hq hc Y V s x i M z) = rows hκ hq hc Y F V T s x n i M z := by
  let y := point hκ (hq s) (Y s x) (F s x) i
  let v := point hκ (hq s) (V s x) (T s x) i
  have hu := finite_eq hc (positive (hq s i) hκ) y v M z n
  simp only [Actual.Ancestor.Marginal.Grade.quotient,Actual.Ancestor.Marginal.Grade.mean,
    PowerSeries.smul_eq_C_mul] at hu
  exact hu

include b h he ht in
theorem projected {L : ℕ → ℝ} (hL : Tendsto L l atTop)
    (hR : L =o[l] fun s => (R s:ℝ)) (B E : ℝ) (d k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i : ℕ, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s →
      ∃ a : Direction, ∀ M : ℕ, L s^2 ≤ M →
        Posterior.Envelope (q s (i+1)) d (2*k) (exp (-(E*L s)))
          (fun z => predicted hκ hq hc Y (corrected hκ hq F V) s x i M z -
            (value hκ hq (corrected hκ hq F V) s x (i+1) M z + a)) := by
  filter_upwards [(eventually_all_finset (range (d+1))).mpr fun n _ =>
    precise b h he ht hL hR B E n k hk] with s hp x hx i hi
  let V' := corrected hκ hq F V
  refine ⟨PowerSeries.mk (constant hκ hq hc Y F V' T s x i),fun M hM n hn => ?_⟩
  simp only [map_sub,map_add,predicted_coeff hκ hq hc Y F (corrected hκ hq F V) T,value,PowerSeries.coeff_mk]
  have h₀ := hp n (mem_range_succ_iff.mpr hn) x hx i hi M hM
  unfold Comparison at h₀
  convert h₀ using 2
  ext y
  simp only [V',Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

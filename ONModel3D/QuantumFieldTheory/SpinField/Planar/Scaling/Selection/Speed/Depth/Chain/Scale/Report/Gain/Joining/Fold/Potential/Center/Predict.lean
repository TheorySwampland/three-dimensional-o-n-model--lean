module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean

/-! Compare the normalized prediction with the original solve on the same physical cell. -/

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
    {Y : Fields X q} {F : Laws A X S} {V : Fields X q} {T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

namespace Center

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)


open Chain.Scale.Report.Gain.Carrier (advance_apply blockSum_apply)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem volume {p z : Letters A} (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (ht : K.push p = z) :
    advance hh hp ht (Hilbert.tests p).one = ((width m:ℝ)^3) • (Hilbert.tests z).one := by
  rw [advance_apply,blockSum_apply,map_sum]
  simp_rw [Meet.Restart.Layer.translate_one,Meet.Reading.Reverse.constant]
  rw [sum_const,card_univ,Fintype.card_coe,box_card,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow]
  rfl

variable (hc hκ hq hh Y F V T) (s : ℕ) (x : X) (i : ℕ) (ht : K.push (q s i) = q s (i+1))

def predict (n : ℕ) : Hilbert (q s (i+1)) :=
  advance (hh s i) (positive (hq s i) hκ) ht (V s x n i) +
    summed (q s (i+1)) (source hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) n i).1

def residual (n : ℕ) : Hilbert (q s (i+1)) :=
  V s x n (i+1) - predict hc hκ hq hh Y F V T s x i ht n

def target : ℕ → Hilbert (q s (i+1)) :=
  adjust (positive (hq s (i+1)) hκ) (fun j => F s x j (i+1))
    (predict hc hκ hq hh Y F (corrected hκ hq F V) T s x i ht)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem predict_corrected (n : ℕ) :
    predict hc hκ hq hh Y F (corrected hκ hq F V) T s x i ht n =
      predict hc hκ hq hh Y F V T s x i ht n -
        (scalar hκ hq F V s x n i * (width m:ℝ)^3) • (Hilbert.tests (q s (i+1))).one := by
  rw [predict,predict,same_source,corrected_eq,map_sub,map_smul,volume,smul_smul]
  abel

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem identity (n : ℕ) (hz : ∀ j < n, F s x j (i+1) 1 = 0) :
    corrected hκ hq F V s x n (i+1) - target hc hκ hq hh Y F V T s x i ht n =
      adjust (positive (hq s (i+1)) hκ) (fun j => F s x j (i+1))
        (residual hc hκ hq hh Y F V T s x i ht) n := by
  unfold target
  rw [independent _ _ hz (V := predict hc hκ hq hh Y F V T s x i ht)
    (fun j _ => ⟨_,predict_corrected hc hκ hq hh Y F V T s x i ht j⟩)]
  exact (adjust_sub (positive (hq s (i+1)) hκ) (fun j => F s x j (i+1))
    (fun j => V s x j (i+1)) (predict hc hκ hq hh Y F V T s x i ht) n).symm

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

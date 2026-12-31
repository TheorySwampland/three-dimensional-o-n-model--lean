module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer

/-! Passing the decay bound through the finite sum permits the
forward recurrence to be assembled before or after summing the
layers. Centering and invariance are linear as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Finset Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance summed_scale summed_sum)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m n k : ℕ} {q : ℕ → Letters A}
    {K : Channel (width m) A} {κ d D e B : ℝ} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hq : ∀ i, Lower (q i) κ} {β : Group3 →* Equiv.Perm A}
    {u : ∀ n, Sampling X (n+1)} {w : Solve q s X} {Y : X → Field q} {F : X → Law A s}

namespace Built

theorem centered (h : Built hc hκ hq u w Y F) (n j : ℕ)
    (hv : ∀ i, Physical.Centered ((applyAt hc hκ hq u w Y F n i).1 j)) (x : X) :
    Physical.Centered (Y x n j) := by
  unfold Physical.Centered at *
  rw [(h n x j).1,assemble,inner_sum]
  exact sum_eq_zero fun i _ => by rw [inner_smul_right,hv,mul_zero]

theorem invariant (h : Built hc hκ hq u w Y F) (n j : ℕ)
    (hv : ∀ i, Update.Invariant β
      (canonical (positive (hq j) hκ) ((applyAt hc hκ hq u w Y F n i).1 j))) (x : X) :
    Update.Invariant β (layers hκ hq (Y x) n j) := by
  change Update.Invariant β (canonical (positive (hq j) hκ) (Y x n j))
  rw [(h n x j).1,assemble_map,assemble]
  exact symmetric_sum fun i _ => symmetric_scale (hv i) _

theorem summed_source (h : Built hc hκ hq u w Y F) (n j : ℕ) (he : 0 < e)
    (hz : ∀ i, Decays (q (j+1)) 2 e D
      (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i)) n j).1) (x : X) :
    summed (q (j+1)) (source hc hκ hq (Y x) (F x) n j).1 =
      assemble (u n) (fun i => summed (q (j+1))
        (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i)) n j).1) x := by
  have h₀ : assemble (u n) (fun i =>
      source hc hκ hq (Y ((u n).point i)) (F ((u n).point i)) n j) x =
      source hc hκ hq (Y x) (F x) n j := h.grade n j (u n) x
  rw [← h₀,assemble,Prod.fst_sum]
  simp only [Prod.smul_fst]
  rw [summed_sum (k := 1) (fun i _ => (hz i).scale (basis (u n) i x)) he le_rfl]
  simp only [summed_scale,assemble]

theorem error [Nonempty A] (h : Built hc hκ hq u w Y F) (n j : ℕ) (hh : Homogeneous (q j))
    (ht : K.push (q j) = q (j+1)) (he : 0 < e)
    (hz : ∀ i, Decays (q (j+1)) 2 e D
      (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i)) n j).1)
    (hk : 1 ≤ k) (hd : 0 < d) (hB : 0 ≤ B)
    (ha : ∀ i, Source.Bound (q (j+1)) k d B
      ((applyAt hc hκ hq u w Y F n i).1 (j+1) -
        (advance hh (positive (hq j) hκ) ht ((applyAt hc hκ hq u w Y F n i).1 j) +
          summed (q (j+1)) (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i)) n j).1)))
    (x : X) : Source.Bound (q (j+1)) k d (factor (u n) x * B)
      (Y x n (j+1) - (advance hh (positive (hq j) hκ) ht (Y x n j) +
        summed (q (j+1)) (source hc hκ hq (Y x) (F x) n j).1)) := by
  rw [(h n x (j+1)).1,(h n x j).1,h.summed_source n j he hz]
  have h₁ := assemble_forward (u n) x hk hd hB ha
  simpa only [assemble,map_sum,map_smul,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib] using h₁

end Built

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end

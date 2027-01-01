module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Grade

/-! Carry the centered field, its symmetries and the error estimate through the degree-n interpolation of the direction. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Jet (Solve canonical assemble basis assemble_map factor assemble_forward symmetric_sum symmetric_scale layers)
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
    {u : ∀ n, Sampling X (n+1)} {w₀ w : Solve q s X} {ξ : X}
    {Y V : X → Actual.Jet.Field q} {F T : X → Actual.Jet.Law A s}
    (hy : Actual.Jet.Built hc hκ hq u w₀ Y F)

namespace Built

theorem centered (h : Built hc hκ hq u w ξ Y F V T) (n j : ℕ)
    (hv : ∀ i, Physical.Centered ((atSample hc hκ hq u w Y F V T n i).1 j)) (x : X) :
    Physical.Centered (V x (n+1) j) := by
  unfold Physical.Centered at *
  rw [(h.next n x j).1,assemble,inner_sum]
  exact sum_eq_zero fun i _ => by rw [inner_smul_right,hv,mul_zero]

theorem invariant (h : Built hc hκ hq u w ξ Y F V T) (n j : ℕ)
    (hv : ∀ i, Update.Invariant β
      (canonical (positive (hq j) hκ) ((atSample hc hκ hq u w Y F V T n i).1 j))) (x : X) :
    Update.Invariant β (layers hκ hq (V x) (n+1) j) := by
  change Update.Invariant β (canonical (positive (hq j) hκ) (V x (n+1) j))
  rw [(h.next n x j).1,assemble_map,assemble]
  exact symmetric_sum fun i _ => symmetric_scale (hv i) _

variable [FiniteDimensional ℝ X]
include hy

theorem summed_source (h : Built hc hκ hq u w ξ Y F V T) (n j : ℕ) (he : 0 < e)
    (hz : ∀ i, Decays (q (j+1)) 2 e D
      (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i))
        (V ((u n).point i)) (T ((u n).point i)) (n+1) j).1) (x : X) :
    summed (q (j+1)) (source hc hκ hq (Y x) (F x) (V x) (T x) (n+1) j).1 =
      assemble (u n) (fun i => summed (q (j+1))
        (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i))
        (V ((u n).point i)) (T ((u n).point i)) (n+1) j).1) x := by
  have h₀ : assemble (u n) (fun i =>
      source hc hκ hq (Y ((u n).point i)) (F ((u n).point i))
        (V ((u n).point i)) (T ((u n).point i)) (n+1) j) x =
      source hc hκ hq (Y x) (F x) (V x) (T x) (n+1) j := h.grade hy (n+1) j (u n) x
  rw [← h₀,assemble,Prod.fst_sum]
  simp only [Prod.smul_fst]
  rw [summed_sum (k := 1) (fun i _ => (hz i).scale (basis (u n) i x)) he le_rfl]
  simp only [summed_scale,assemble]

theorem error [Nonempty A] (h : Built hc hκ hq u w ξ Y F V T) (n j : ℕ) (hh : Homogeneous (q j))
    (ht : K.push (q j) = q (j+1)) (he : 0 < e)
    (hz : ∀ i, Decays (q (j+1)) 2 e D
      (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i))
        (V ((u n).point i)) (T ((u n).point i)) (n+1) j).1)
    (hk : 1 ≤ k) (hd : 0 < d) (hB : 0 ≤ B)
    (ha : ∀ i, Source.Bound (q (j+1)) k d B
      ((atSample hc hκ hq u w Y F V T n i).1 (j+1) -
        (advance hh (positive (hq j) hκ) ht ((atSample hc hκ hq u w Y F V T n i).1 j) +
          summed (q (j+1)) (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i))
        (V ((u n).point i)) (T ((u n).point i)) (n+1) j).1)))
    (x : X) : Source.Bound (q (j+1)) k d (factor (u n) x * B)
      (V x (n+1) (j+1) - (advance hh (positive (hq j) hκ) ht (V x (n+1) j) +
        summed (q (j+1)) (source hc hκ hq (Y x) (F x) (V x) (T x) (n+1) j).1)) := by
  rw [(h.next n x (j+1)).1,(h.next n x j).1,h.summed_source hy n j he hz]
  have h₁ := assemble_forward (u n) x hk hd hB ha
  simpa only [assemble,map_sum,map_smul,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib] using h₁

end Built

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

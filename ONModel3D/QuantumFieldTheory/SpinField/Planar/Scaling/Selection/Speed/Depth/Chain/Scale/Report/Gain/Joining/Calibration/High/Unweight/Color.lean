module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Color

/-! Move a color permutation across any weighted local measure. On
both sides each point acquires precisely the same mark factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Local point readAt)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Mark.Orbit (turn push polarity)
open Initial.Window (shrink)
open Recovery.Letter.Restart.Symmetry (Signed)
open Eliminate (low)
open QFTInfra.Foundation (Point)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : Supply κ Q Δ p d u η)

theorem turn_count (s : Signed (Fin 2)) (w : Local X.F u) :
    count (turn s w).val.2 = count w.val.2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Mark.Orbit.changeItem s (w.val.2 i)).marks = _
  cases w.val.2 i <;> rfl

theorem single_compare (hd : 3 ≤ d) (w : Local X.F u) (j : Fin 2) (y : Point 2) :
    N.eval _ (point η w) (readAt X.h.fit.one X.h.upper η (Initial.single j y) X.o X.base) =
      X.m.a^count w.val.2 * N.eval _ (point η w)
        (readAt X.h.fit.one X.h.upper η (Initial.single j y) (X.plain hd)
          (X.F.slice (X.plain hd) η.width)) := by
  change Slot.pairing X.h.fit.one X.h.upper η (Initial.single j y) X.o X.base (point η w) =
    X.m.a^count w.val.2 * Slot.pairing X.h.fit.one X.h.upper η (Initial.single j y) (X.plain hd)
      (X.F.slice (X.plain hd) η.width) (point η w)
  rw [Slot.pairing_point,Slot.pairing_point,base,X.F.put_slice,X.F.put_slice,X.compare hd,
    count_join]
  have he : count (Initial.single j y).2 = 0 := Finset.sum_eq_zero fun _ _ => rfl
  rw [he,zero_add]

variable {b : Mark.Book κ} {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}

theorem color (hd : 3 ≤ d) (s : Signed (Fin 2))
    (ht : b.Printed L D X.F (value X.F.cost X.F.period_pos (X.plain hd) η.width))
    (he : X.F.ends = b.ends) (hg : ∀ y, Mark.gram X.F L (D y) = y)
    (hs : Mark.Similar L) (hi : Mark.Orbit.Invariant b ℝ) (hk : ∀ a, Mark.Keeps L a)
    (j : Fin 2) {y : Point 2} (hy : 1 + X.F.protect < ‖y‖)
    (n : ℕ) (M : Mass X.F u) :
    N.eval _ (shrink X.h n (push s⁻¹ M))
      (readAt X.h.fit.one X.h.upper η (Initial.single j y) X.o X.base) =
    s.sign j * N.eval _ (shrink X.h n M)
      (readAt X.h.fit.one X.h.upper η (Initial.single (s.perm j) y) X.o X.base) := by
  let P := readAt X.h.fit.one X.h.upper η (Initial.single j y) X.o X.base
  let T := readAt X.h.fit.one X.h.upper η (Initial.single (s.perm j) y) X.o X.base
  obtain ⟨A,hA⟩ := Window.shrink_tested X.h n P
  obtain ⟨B,hB⟩ := Window.shrink_tested X.h n T
  have hf : Tested (fun Z => N.eval _ (shrink X.h n (push s⁻¹ Z)) P) :=
    ⟨Mark.Orbit.pull s⁻¹ A,fun Z => hA _⟩
  have hu : Tested (fun Z => s.sign j * N.eval _ (shrink X.h n Z) T) :=
    ⟨s.sign j • B,fun Z => by simp only [map_smul,smul_eq_mul,hB]⟩
  refine congrFun (hf.ext_point η hu ?_) M
  intro w
  unfold P T
  rw [Mark.Orbit.push_point,map_smul,Window.shrink_point,Window.shrink_point,
    Reading.reduced_turn,map_smul,_root_.smul_apply,smul_eq_mul,
    ← Reading.reduced_sign X.h s⁻¹ n w,X.single_compare hd,X.single_compare hd,
    X.turn_count,mul_left_comm,mul_left_comm (s.sign j)]
  exact congrArg (_ * ·) (Reading.point_color X.h s ht he hg hs hi hk j hy _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end

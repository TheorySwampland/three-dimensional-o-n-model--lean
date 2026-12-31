module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Scale

/-! The invertible detector and the stationary entries belong to
one rescaled response. The induced long-period response has trivial
kernel at every larger width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Module
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Letter.Period

variable {κ κ' ι ι' : Type}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [Nonempty κ']
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype ι'] [MeasurableSpace ι'] [DiscreteMeasurableSpace ι']
    {F : Frame κ} {H : Frame κ'} {N : Tuning κ} {M : Tuning κ'}
    {r : ℕ} {o : F.Tables} {p : H.Tables} {V W : Family → ℝ}
    (s : F.Solvable ι N r o V) (t : H.Solvable ι' M r p W)
    {w : Wide} {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    {ρ K β γ u : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (base F H o p) 0 w.val ρ K) (hw : 0 < w.val)
    {P : Space F H → (Fin r → ℝ) →L[ℝ] E} {J : (Fin r → ℝ) ≃L[ℝ] E}
    (b : Basis (Fin r) ℝ E) (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (base F H o p (w.val*β)))
    (hj : P (base F H o p (w.val*β)) = J.toContinuousLinearMap)
    {Z : Fin r → MvPowerSeries (Fin r) ℝ} {hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0}
    (q : ∀ n, Letter.Period.Magnetic.Direction.Evaluation
      (Letter.Period.Magnetic.insertion (R.rescale hw) b hβ hb hp hj) Z n hz)
    {X : F.Tone → MvPowerSeries (Fin r) ℝ} {Y : H.Tone → MvPowerSeries (Fin r) ℝ}

set_option maxHeartbeats 600000 in
theorem measured {v : Wide} {D : Table.Map F.Tone →L[ℝ] E}
    (hr : R.map = field s t w C) (hc : C (base F H o p w.val) = 1)
    (hbu : w.val*β ≤ u) (hug : u < γ) (hg : γ ≤ 1) (hbv : w.val*β < v.val)
    (hJ : D.comp (s.flow (w.val*β) v.val (F.slice o (w.val*β))) = J.toContinuousLinearMap)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (Z i)) = 0)
    (h : Covers X Y)
    (hL : ∀ n i, (q n).value 0 (fun x => x i) =
      Separated.project Z n (QuotientRing.read Z n (Sum.elim X Y i))) :
    Function.Injective (t.flow u γ (H.slice p u)) := by
  have he := compare (R.rescale hw) b hβ hb hp hj q hd h hL
  refine injective s t (mul_pos hw (half_pos hβ)).le
    (mul_lt_mul_of_pos_left (half_lt_self hβ) hw)
    (mul_le_of_le_one_right hw.le hb) hbu hug hg hbv v.le_one hJ hc ?_
  rw [← hr]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
end

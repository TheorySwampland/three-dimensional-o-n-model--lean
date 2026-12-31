module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Tabulate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Network

/-! The representative uses the exact dyadic widths of the
normalized response. Every narrower chart agrees with the first
after widening, as an analytic germ before evaluating the jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Module Filter
open Letter.Period Letter.Period.Magnetic
open Direction (width width_le width_lt width_pos Representative)
open Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open scoped Topology

variable {κ τ : Type} {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables}
    {r : ℕ} {ρ K β : ℝ} {w : Wide} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (base F H o p) 0 w.val ρ K) (hw : 0 < w.val)
    {P : Space F H → (Fin r → ℝ) →L[ℝ] E} {J : (Fin r → ℝ) ≃L[ℝ] E}
    (e : Basis (Fin r) ℝ E) (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (base F H o p (w.val*β)))
    (hj : P (base F H o p (w.val*β)) = J.toContinuousLinearMap)

def band (w : Wide) (hβ : 0 < β) (hb : β ≤ 1) (k : ℕ) : Wide :=
  ⟨w.val * (width k * β),mul_nonneg w.nonneg (mul_pos (width_pos k) hβ).le,
    (mul_le_of_le_one_right w.nonneg ((mul_le_of_le_one_left hβ.le (width_le k)).trans hb)).trans
      w.le_one⟩

theorem band_base : (band w hβ hb 0).val = w.val*β := by
  change w.val * (1*β) = _
  rw [one_mul]

theorem band_le (k : ℕ) : (band w hβ hb k).val ≤ w.val*β :=
  mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hβ.le (width_le k)) w.nonneg

include hw in
theorem band_pos (k : ℕ) : 0 < (band w hβ hb k).val :=
  mul_pos hw (mul_pos (width_pos k) hβ)

include hw in
theorem band_lt (k : ℕ) : (band w hβ hb (k+1)).val < (band w hβ hb k).val :=
  mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (width_lt k) hβ) hw

local notation "d" => Letter.Period.Magnetic.insertion (R.rescale hw) e hβ hb hp hj

theorem relax_eq (k : ℕ) :
    (d).relax k = widen F H (band w hβ hb (k+1)).val (band w hβ hb k).val :=
  Response.scaled hw (mul_le_mul_of_nonneg_right (width_lt k).le hβ.le)

theorem first (z : Representative d) (k : ℕ) :
    widen F H (band w hβ hb k).val (w.val*β) ∘ z.table k =ᶠ[𝓝 0] z.table 0 := by
  induction k with
  | zero =>
    rw [band_base,widen,Table.relax_self]
    exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    have hc := z.restrict k
    rw [relax_eq] at hc
    filter_upwards [hc,ih] with x hx hy
    rw [Function.comp_apply,← widen_comp F H (band_lt hw hβ hb k).le (band_le hβ hb k)]
    exact (congrArg _ hx).trans hy

variable {Z : Fin r → MvPowerSeries (Fin r) ℝ}
    {X Y : Family → MvPowerSeries (Fin r) ℝ}

theorem stair (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0) (M : ℕ)
    (hs : w.val ≤ 1/10)
    (hX : ∀ (η : Wide) i, MvPowerSeries.constantCoeff (scaled F X η.val i) = F.slice o η.width i)
    (hY : ∀ (η : Wide) i, MvPowerSeries.constantCoeff (scaled H Y η.val i) = H.slice p η.width i)
    (ht : Tabulated Z M F X) (hu : Tabulated Z M H Y) :
    ∃ z : Representative d, ∀ k t, z.value Z M k (Table.eval t) =
      reduce Z M (Sum.elim (scaled F X (band w hβ hb k).val) (scaled H Y (band w hβ hb k).val) t) :=
  reconstruct Z M hz (band w hβ hb) (band_pos hw hβ hb) (fun k => (band_lt hw hβ hb k).le)
    (fun k => (band_le hβ hb k).trans ((mul_le_of_le_one_right hw.le hb).trans hs))
    (fun _ => rfl) (relax_eq R hw e hβ hb hp hj) hX hY ht hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
end

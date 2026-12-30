module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Rung
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Bordered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Summing the released ladder coefficients and the two columns of the
border by the geometric series of the radial channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory
open scoped Ring

variable {κ : Type} [Fintype κ]

namespace Channel

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t : H →L[ℝ] H} {f : (κ → ℝ) →L[ℝ] H} {g : H →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ} {m : ℕ} {e : (Fin m → ℝ) →L[ℝ] H} {β q : ℝ}
    (h : Channel (β • t) f g D e q)
include h

theorem sum_entry (i j : κ) :
    HasSum (fun n : ℕ => β^(n+1) * entry i j (coefficient t f g D n))
      (entry i j (sum (β • t) f g D)) := by
  refine ((entry i j).hasSum h.total).congr_fun fun n => ?_
  rw [coefficient_smul,map_smul,smul_eq_mul]

open scoped Classical in
theorem anchor_entry (i : κ) (c : Fin m) :
    HasSum (fun n : ℕ => β^n * g ((rest t f g D ^ n) (e (Pi.single c 1))) i)
      (entry i c (anchor (β • t) f g D e)) := by
  have hr : ‖rest (β • t) f g D‖ < 1 := h.contract.trans_lt h.small
  let L : (H →L[ℝ] H) →L[ℝ] (Fin m → ℝ) →L[ℝ] κ → ℝ :=
    (ContinuousLinearMap.compL ℝ (Fin m → ℝ) H (κ → ℝ) g).comp
      ((ContinuousLinearMap.compL ℝ (Fin m → ℝ) H H).flip e)
  refine ((entry i c).hasSum (L.hasSum (hasSum_geom_series_inverse _ hr))).congr_fun fun n => ?_
  symm
  change entry i c (g.comp ((rest (β • t) f g D ^ n).comp e)) = _
  rw [entry_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    rest_smul,smul_pow,_root_.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  have hsingle (d₁ d₂ : DecidableEq (Fin m)) :
      @Pi.single (Fin m) (fun _ => ℝ) (fun _ => inferInstance) d₁ c 1 =
      @Pi.single (Fin m) (fun _ => ℝ) (fun _ => inferInstance) d₂ c 1 := by
    rw [Subsingleton.elim d₁ d₂]
  exact congrArg (fun z => β^n * g ((rest t f g D ^ n) (e z)) i)
    (hsingle (fun x y => Classical.propDecidable (x = y)) (inferInstance : DecidableEq (Fin m)))

end Channel

namespace Frame

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {F : Frame κ} {o : F.Tables}

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem release_rung (F : Frame κ) (n : ℕ) :
    F.release n * F.rung (n+1) * (F.ratio.val^n)⁻¹ = 1 := by
  have hr := F.ratio.property.ne'
  rw [release,rung]
  field_simp

theorem propagator_sum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t : H →L[ℝ] H} {f : (κ → ℝ) →L[ℝ] H} {g : H →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ} {m : ℕ} {e : (Fin m → ℝ) →L[ℝ] H} {β q : ℝ}
    (h : Channel (β • t) f g D e q)
    (S : F.Quantity o (ℕ × (κ × κ))) (hS : S.weight = Weight.one)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) (V : Family → ℝ)
    (hs : ∀ n i j, S.form V (n,i,j) = F.rung (n+1) * entry i j (Channel.coefficient t f g D n))
    (hg : ∀ n, G.form V n = (F.ratio.val^n)⁻¹ * β^(n+1)) (i j : κ) :
    (F.propagator S hS G hG).form V (i,j) = entry i j (Channel.sum (β • t) f g D) := by
  change (∫ n : ℕ, F.release n * (S.form V (n,i,j) * G.form V n) ∂Measure.count) = _
  refine count_series ((h.sum_entry i j).congr_fun fun n => ?_)
  rw [hs,hg]
  calc
    _ = (F.release n * F.rung (n+1) * (F.ratio.val^n)⁻¹) *
      (β^(n+1) * entry i j (Channel.coefficient t f g D n)) := by ring
    _ = _ := by rw [release_rung,one_mul]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Stair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Dual

/-! The normalized column in either table only needs the detector
and the transition at the first width. This equality holds on a
neighborhood at each fixed dyadic step. -/

public section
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

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ]
    {σ₁ σ₂ : Type} [Fintype σ₁] [MeasurableSpace σ₁] [DiscreteMeasurableSpace σ₁]
    [Fintype σ₂] [MeasurableSpace σ₂] [DiscreteMeasurableSpace σ₂]
    {N : Tuning κ} {U : Tuning τ} {V W : Family → ℝ}
    (s : F.Solvable σ₁ N r o V) (t : H.Solvable σ₂ U r p W)
    {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}

local notation "d" => Letter.Period.Magnetic.insertion (R.rescale hw) e hβ hb hp hj

set_option maxHeartbeats 700000 in
theorem column (z : Representative d) (hR : R.map = Joint.field s t w C) (k : ℕ) (i : Fin r) :
    let u := (band w hβ hb (k+1)).val
    let v := (band w hβ hb k).val
    let S := backward e J (P ∘ z.table 0)
    let T := C ∘ widen F H (w.val*β) w.val ∘ z.table 0
    z.velocity k i =ᶠ[𝓝 0] fun y =>
      pair (s.flow u v (left (z.table (k+1) y)) (S y (Pi.single i 1)),
        t.flow u v (right (z.table (k+1) y)) (T y (S y (Pi.single i 1)))) := by
  intro u v S T
  have h₀ : u ≤ w.val*β := band_le hβ hb (k+1)
  have hl := Response.scaled (hc := cost_nonneg F H) (hm := measurable_cost F H) hw
    (mul_le_of_le_one_left hβ.le (width_le (k+1)))
  filter_upwards [first R hw e hβ hb hp hj z (k+1)] with y hy
  let x := z.table (k+1) y
  change widen F H u (w.val*β) x = z.table 0 y at hy
  have hC : widen F H u w.val x = widen F H (w.val*β) w.val (z.table 0 y) := by
    rw [← hy,widen_comp _ _ h₀ (mul_le_of_le_one_right hw.le hb)]
  have hs : S y (Pi.single i 1) = Chart.back J (P (z.table 0 y)) (e i) := by
    change Chart.back J (P (z.table 0 y)) (e.equivFunL.symm (Pi.single i 1)) = _
    rw [basis_single]
  change R.map u v x (Chart.back J (P (Table.relax (fun t => w.val * cost F H t)
    (fun t => mul_nonneg hw.le (cost_nonneg F H t)) ((measurable_cost F H).const_mul _)
    (width (k+1)*β) β x)) (e i)) = _
  rw [hl]
  change R.map u v x (Chart.back J (P (widen F H u (w.val*β) x)) (e i)) = _
  rw [hy,← hs,hR,field_apply,hC]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Shell

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! On an isolated shell subtract the velocity at its magnetic point.
The omitted constant multiplies a translation flux independent of radius. -/

open Metric

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ C L : ℝ} {n j k : ℕ}
  {v : Fin 3 → RealTest} {y : Config 2 n} {x : Point 2}

variable {D : ℝ}

def GateBound (D : ℝ) : Prop :=
  ∀ k (p x : Point 2) (a : Fin 3),
    |fderiv ℝ (gate k p) x (Pi.single a 1)| ≤ D / width k

def offset (v : Fin 3 → RealTest) (b : Fin 3) (p x : Point 2) : ℝ :=
  v b x - v b p

theorem offset_continuous (v : Fin 3 → RealTest) (b : Fin 3) (p : Point 2) :
    Continuous (offset v b p) := (v b).continuous.sub continuous_const

theorem mode_freeze (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (h : Apart k y) (v : Fin 3 → RealTest) (a : Fin n) (b : Fin 3) :
    mode G l k y a b (v b) =
      mode G l k y a b (offset v b (y a)) + v b (y a) * translation G l a b k y := by
  let u := offset v b (y a)
  let w : Point 2 → ℝ := fun _ => v b (y a) * 1
  have he : ⇑(v b) = u + w := by
    funext x
    simp [u,w,offset]
  have hm := mode_add hc h l a b (offset_continuous v b (y a))
    (continuous_const (y := v b (y a) * 1))
  calc
    _ = mode G l k y a b (u + w) := congrArg (mode G l k y a b) he
    _ = _ := hm.trans (congrArg (_ + ·) (mode_const_mul G l k y a b (v b (y a)) (fun _ => 1)))

theorem EntryBound.traction (h : EntryBound G Δ n C) (hC : 0 ≤ C)
    (hv : Velocity v L) (hL : 0 ≤ L) (hg : GateBound D) (hD : 0 ≤ D)
    (i : Fin n) (l : Fin n → Fin 2) (hy : Apart k y) (a : Fin n) (b : Fin 3)
    (x : Point 2) :
    |WardFlux.traction G l k y a b x * offset v b (y a) x| ≤
      6 * C * D * L * envelope Δ i y / width k ^ 3 := by
  have hw := width_pos k
  have he := envelope_nonneg Δ i y
  by_cases hx : x ∈ tsupport (fderiv ℝ (gate k (y a)))
  · have hz : ‖x-y a‖ ≤ 2 * width k := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp (gate_derivative_support k (y a) hx).1
    have hsep := (gate_separation hy le_rfl hx).1
    have hb := h i l y hy.injective _ hw (width_le_one k) x hsep
    rw [WardFlux.traction, Finset.sum_mul]
    calc
      _ ≤ ∑ _u : Fin 3, (C * envelope Δ i y / width k ^ 3) * (D / width k) *
          (L * (2 * width k)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hb u b) (hg _ _ _ u) (abs_nonneg _) (by positivity))
          ((hv.diff b x (y a)).trans (mul_le_mul_of_nonneg_left hz hL))
          (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

  have ht : x ∉ tsupport (WardFlux.traction G l k y a b) :=
    fun h' => hx (traction_support _ _ _ _ _ _ h')
  rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, abs_zero]
  positivity

theorem EntryBound.mode_le (h : EntryBound G Δ n C) (hC : 0 ≤ C)
    (hv : Velocity v L) (hL : 0 ≤ L) (hg : GateBound D) (hD : 0 ≤ D)
    (i : Fin n) (l : Fin n → Fin 2) (hy : Apart k y) (a : Fin n) (b : Fin 3) :
    |mode G l k y a b (offset v b (y a))| ≤
      (6 * C * D * L * ballMass) * envelope Δ i y := by
  have hw := width_pos k
  rw [mode, abs_neg]
  refine (compact_integral (isCompact_closedBall (y a) (2 * width k))
    (h.traction hC hv hL hg hD i l hy a b) ?_).trans_eq ?_
  · intro x hx
    have ht : x ∉ tsupport (WardFlux.traction G l k y a b) := fun h' =>
      hx (gate_derivative_support k (y a) (traction_support _ _ _ _ _ _ h')).1
    rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  rw [volume_shell]
  field_simp

theorem EntryBound.mode_change (h : EntryBound G Δ n C) (hc : G.IsConformal (fun _ => Δ))
    (hC : 0 ≤ C) (hv : Velocity v L) (hL : 0 ≤ L) (hg : GateBound D) (hD : 0 ≤ D)
    (i : Fin n) (l : Fin n → Fin 2) (hy : Apart j y) (hjk : j ≤ k) (a : Fin n) (b : Fin 3) :

    |mode G l k y a b (v b) - mode G l j y a b (v b)| ≤
      (12 * C * D * L * ballMass) * envelope Δ i y := by
  rw [mode_freeze hc l (hy.mono hjk), mode_freeze hc l hy,
    translation_eq hc hy hjk, add_sub_add_right_eq_sub]
  exact (abs_sub _ _).trans ((add_le_add
    (h.mode_le hC hv hL hg hD i l (hy.mono hjk) a b)
    (h.mode_le hC hv hL hg hD i l hy a b)).trans_eq (by ring))

theorem EntryBound.finer (h : EntryBound G Δ n C) (hc : G.IsConformal (fun _ => Δ))
    (hC : 0 ≤ C) (hv : Velocity v L) (hL : 0 ≤ L) (hg : GateBound D) (hD : 0 ≤ D)
    (hh : ∀ b, HasCompactSupport ⇑(v b)) (i : Fin n) (l : Fin n → Fin 2)
    (hy : Apart j y) (hjk : j ≤ k) :
    |center G l v k y - center G l v j y| ≤
      ((n:ℝ) * (36 * C * D * L * ballMass)) * envelope Δ i y := by
  rw [center_eq_charge hc l hh (hy.mono hjk), center_eq_charge hc l hh hy,
    charge_eq_sum hc (hy.mono hjk), charge_eq_sum hc hy, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin 3,
        (12 * C * D * L * ballMass) * envelope Δ i y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [← Finset.sum_sub_distrib]

      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
        h.mode_change hc hC hv hL hg hD i l hy hjk a b)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

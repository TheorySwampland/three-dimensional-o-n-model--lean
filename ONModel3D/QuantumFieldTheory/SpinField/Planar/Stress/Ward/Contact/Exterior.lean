module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Norm

/-! Each separated spectator configuration defines a single vector with
uniform Wick bound, independent of the radius of the marked shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {n : ℕ} {x : Point 2} {y : Config 2 n} {r ρ : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

def receiver (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2)
    (hr : 0 < r) (hy : Function.Injective y) (hd : ∀ j, 2 ≤ r * radius (y j - x)) : Space G Δ :=
  let b := external l (magnify_injective (p := (x,y)) hr hy) (Wick.exterior hr hd)
  ((r ^ Δ)^n * b.scale Δ) • vector G Δ b

theorem receiver_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2) (hr : 0 < r)
    (hy : Function.Injective y) (hd : ∀ j, 2 ≤ r * radius (y j - x)) :
    ‖receiver G Δ l hr hy hd‖ ≤ Wick.count n * orderedWeight Δ x y := by
  have he := Wick.majorant_le hν hS h hG hr x l y hy hd
  rw [majorant_eq G Δ l (magnify_injective (p := (x,y)) hr hy) (Wick.exterior hr hd),
    ← inner_vector hc, real_inner_self_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Wick.count_pos _).le (orderedWeight_nonneg _ _ _))).mp
  rw [receiver, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_assoc]
  exact he

private theorem marked_move (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (ht : UnitRadius (r*ρ)) (hz : Shell z)
    (hq : 0 < q) (hq' : q < 1/16) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ j, 2 ≤ r * radius (y j - x))
    (A : Tensor) (i : Fin 2) :
    splitStress G Δ B (ρ*q) A x (.inl ∘ Fin.cons i l) (Fin.cons (ρ • z + x) y) =
      r⁻¹ ^ (-((n+1:ℕ):ℝ)*Δ-3) * splitStress G Δ B ((r*ρ)*q) A 0
        (.inl ∘ Fin.cons i l) (Fin.cons ((r*ρ) • z) (magnify r (x,y))) := by
  let v := magnify r (x,y)
  have hv : ∀ j, 1 < radius (v j) := Wick.exterior hr hd
  have hm : radius ((r*ρ) • z) < 1 := by
    rw [Geometry.radius_smul ht.1.le]
    exact (mul_le_of_le_one_left (by exact Real.sqrt_nonneg _) ht.2).trans_lt
      (hz.2.trans_lt (by norm_num))
  have hi : Function.Injective (Fin.cons ((r*ρ) • z) v) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, magnify_injective (p := (x,y)) hr hy⟩
    rintro ⟨j,hj⟩
    exact (hm.trans (hv j)).ne (congrArg radius hj.symm)
  have hs : ∀ j, r*ρ*q < radius ((Fin.cons ((r*ρ) • z) v : Config 2 (n+1)) j) := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Fin.cons_zero, Geometry.radius_smul ht.1.le]
      exact mul_lt_mul_of_pos_left (by linarith [hz.1]) ht.1
    · rw [Fin.cons_succ]
      exact (mul_le_of_le_one_left hq.le ht.2).trans_lt (by linarith [hv k])
  have ha := move_split hc (inv_pos.mpr hr) (mul_pos ht.1 hq) A B (Fin.cons i l) hi hs x
  have he : (fun j => r⁻¹ • (Fin.cons ((r*ρ) • z) v : Config 2 (n+1)) j + x) = Fin.cons (ρ • z + x) y := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Fin.cons_zero, Fin.cons_zero, smul_smul, inv_mul_cancel_left₀ hr.ne']
    · simp only [Fin.cons_succ, v, magnify, inv_smul_smul₀ hr.ne', sub_add_cancel]
  rw [he, mul_assoc r ρ, inv_mul_cancel_left₀ hr.ne'] at ha
  rw [mul_assoc r ρ]
  exact ha

private theorem dilate_factor (hr : 0 < r) (hρ : 0 < ρ) (n : ℕ) (Δ : ℝ) :
    r⁻¹ ^ (-((n+1:ℕ):ℝ)*Δ-3) = ρ ^ (-(Δ+3)) * (r ^ Δ)^n * (r*ρ) ^ (Δ+3) := by
  rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, Real.mul_rpow hr.le hρ.le,
    ← Real.rpow_mul_natCast hr.le, Real.rpow_neg hρ.le]
  have hρ' := (Real.rpow_pos_of_pos hρ (Δ+3)).ne'
  rw [show -( -((n+1:ℕ):ℝ)*Δ-3) = Δ*(n:ℝ)+(Δ+3) by push_cast; ring, Real.rpow_add hr]
  field_simp

theorem split_packet (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : 0 < r) (hρ : 0 < ρ) (ht : UnitRadius (r*ρ)) (hz : Shell z)
    (hq : 0 < q) (hq' : q < 1/16) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ j, 2 ≤ r * radius (y j - x))
    (A : Tensor) (i : Fin 2) :
    splitStress G Δ B (ρ*q) A x (.inl ∘ Fin.cons i l) (Fin.cons (ρ • z + x) y) =
      ρ ^ (-(Δ+3)) * ⟪flow G Δ (r*ρ) (packet G Δ B q A i z), receiver G Δ l hr hy hd⟫_ℝ := by
  rw [marked_move hc hr ht hz hq hq' l hy hd A i, dilate_factor hr hρ, receiver,
    real_inner_smul_right, flow_packet_inner hc hb ht hz hq hq', external_outer]
  have he := ((external l (magnify_injective (p := (x,y)) hr hy)
    (Wick.exterior hr hd)).scale_pos Δ).ne'
  change _ = ρ ^ (-(Δ+3)) * (_ * ((r*ρ) ^ (Δ+3) * (_ *
    splitStress G Δ B ((r*ρ)*q) A 0 (.inl ∘ Fin.cons i l)
      (Fin.cons ((r*ρ) • z) (magnify r (x,y))))))
  field_simp

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

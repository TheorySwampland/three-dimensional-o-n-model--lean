module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mean.Limit

/-! Linearity in a real insertion for either type of external word.
The full-lattice integrals have a fixed product law. Compactness gives
integrability for every continuous insertion and every finite dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open MeasureTheory

variable (ν : State) (v : Dose)

private theorem integrable {F : Sample Site → ℝ} (hF : Continuous F) :
    Integrable (fun x => F (angles x)) (ν.toMeasure.prod ν.toMeasure) :=
  (hF.comp continuous_angles).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mean_finsetSum {J : Type} (t : Finset J) (F : J → Sample Site → ℝ)
    (h : ∀ j ∈ t, Continuous (F j)) :
    mean ν (fun s => ∑ j ∈ t, F j s) = ∑ j ∈ t, mean ν (F j) :=
  integral_finsetSum t fun j hj => integrable ν (h j hj)

section Insert

variable (P N : Legs)

theorem insert_one : insert ν v P N 1 = physical ν v P N := by
  simp only [insert, Pi.one_apply, mul_one, physical]

private theorem integrable_insert {F : Sample Site → ℝ} (hF : Continuous F) :
    Integrable (fun x => word (spin (angles x)) P N * tilt v (angles x) * F (angles x))
      (ν.toMeasure.prod ν.toMeasure) :=
  integrable ν (((continuous_word continuous_spin P N).mul (continuous_tilt v)).mul hF)

theorem insert_add {F G : Sample Site → ℝ} (hF : Continuous F) (hG : Continuous G) :
    insert ν v P N (fun s => F s + G s) = insert ν v P N F + insert ν v P N G := by
  simp only [insert,mul_add]
  exact integral_add (integrable_insert ν v P N hF) (integrable_insert ν v P N hG)

theorem insert_sub {F G : Sample Site → ℝ} (hF : Continuous F) (hG : Continuous G) :
    insert ν v P N (fun s => F s - G s) = insert ν v P N F - insert ν v P N G := by
  simp only [insert,mul_sub]
  exact integral_sub (integrable_insert ν v P N hF) (integrable_insert ν v P N hG)

theorem insert_const_mul (c : ℝ) (F : Sample Site → ℝ) :
    insert ν v P N (fun s => c * F s) = c * insert ν v P N F := by
  simp only [insert,mean,mul_left_comm _ c,integral_const_mul]

theorem insert_mul_const (F : Sample Site → ℝ) (c : ℝ) :
    insert ν v P N (fun s => F s * c) = insert ν v P N F * c := by
  simp only [mul_comm _ c,insert_const_mul]

theorem insert_div (F : Sample Site → ℝ) (c : ℝ) :
    insert ν v P N (fun s => F s / c) = insert ν v P N F / c := by
  simp only [div_eq_mul_inv,insert_mul_const]

theorem insert_const (c : ℝ) :
    insert ν v P N (fun _ => c) = c * insert ν v P N 1 := by
  simpa only [Pi.one_apply,mul_one] using insert_const_mul ν v P N c 1

theorem insert_sum {J : Type} (t : Finset J) (F : J → Sample Site → ℝ)
    (h : ∀ j ∈ t, Continuous (F j)) :
    insert ν v P N (fun s => ∑ j ∈ t, F j s) = ∑ j ∈ t, insert ν v P N (F j) := by
  simp only [insert,Finset.mul_sum]
  exact integral_finsetSum t fun j hj => integrable_insert ν v P N (h j hj)

end Insert

section Block

variable (p n : List Site)

theorem block_one : block ν v p n 1 =
    observed ν v (p.map (Prod.mk true)) (n.map (Prod.mk true)) := by
  simp only [block,Pi.one_apply,mul_one,observed]

private theorem integrable_block {F : Sample Site → ℝ} (hF : Continuous F) :
    Integrable (fun x => word (folded (angles x)) (p.map (Prod.mk true)) (n.map (Prod.mk true)) *
      tilt v (angles x) * F (angles x)) (ν.toMeasure.prod ν.toMeasure) :=
  integrable ν (((continuous_word continuous_folded _ _).mul (continuous_tilt v)).mul hF)

theorem block_add {F G : Sample Site → ℝ} (hF : Continuous F) (hG : Continuous G) :
    block ν v p n (fun s => F s + G s) = block ν v p n F + block ν v p n G := by
  simp only [block,mul_add]
  exact integral_add (integrable_block ν v p n hF) (integrable_block ν v p n hG)

theorem block_sub {F G : Sample Site → ℝ} (hF : Continuous F) (hG : Continuous G) :
    block ν v p n (fun s => F s - G s) = block ν v p n F - block ν v p n G := by
  simp only [block,mul_sub]
  exact integral_sub (integrable_block ν v p n hF) (integrable_block ν v p n hG)

theorem block_const_mul (c : ℝ) (F : Sample Site → ℝ) :
    block ν v p n (fun s => c * F s) = c * block ν v p n F := by
  simp only [block,mean,mul_left_comm _ c,integral_const_mul]

theorem block_mul_const (F : Sample Site → ℝ) (c : ℝ) :
    block ν v p n (fun s => F s * c) = block ν v p n F * c := by
  simp only [mul_comm _ c,block_const_mul]

theorem block_div (F : Sample Site → ℝ) (c : ℝ) :
    block ν v p n (fun s => F s / c) = block ν v p n F / c := by
  simp only [div_eq_mul_inv,block_mul_const]

theorem block_const (c : ℝ) : block ν v p n (fun _ => c) = c * block ν v p n 1 := by
  simpa only [Pi.one_apply,mul_one] using block_const_mul ν v p n c 1

theorem block_sum {J : Type} (t : Finset J) (F : J → Sample Site → ℝ)
    (h : ∀ j ∈ t, Continuous (F j)) :
    block ν v p n (fun s => ∑ j ∈ t, F j s) = ∑ j ∈ t, block ν v p n (F j) := by
  simp only [block,Finset.mul_sum]
  exact integral_finsetSum t fun j hj => integrable_block ν v p n (h j hj)

end Block
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

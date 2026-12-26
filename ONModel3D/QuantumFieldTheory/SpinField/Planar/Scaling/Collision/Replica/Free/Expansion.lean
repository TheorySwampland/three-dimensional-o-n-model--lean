module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Expansion.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Frame.Restrict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Physical.Pair

/-! At finite support the opening cost is exactly the sum over the
near pairs and the separated triples. The same decomposition applies
both to a fixed choice of layers and to the full symmetric block. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Probe (single continuous_single assign)
open Response (physicalPair continuous_physicalPair)

variable (ν : State) (v : Dose)

theorem insert_probe (P N : Legs) (w : Dose) :
    insert ν v P N (probe w) = ∑ i ∈ w.support, w i * insert ν v P N (single i) := by
  unfold probe
  rw [insert_sum ν v P N w.support (fun i s => w i * single i s)
    (fun i _ => continuous_const.mul (continuous_single i))]
  simp only [insert_const_mul]

theorem block_probe (p n : List Site) (w : Dose) :
    block ν v p n (probe w) = ∑ i ∈ w.support, w i * block ν v p n (single i) := by
  unfold probe
  rw [block_sum ν v p n w.support (fun i s => w i * single i s)
    (fun i _ => continuous_const.mul (continuous_single i))]
  simp only [block_const_mul]

theorem linear_eq (w : Dose) (P N : Legs) :
    linear ν v w P N = physical ν v P N + 2 * insert ν v P N (probe w) := by
  rw [linear,insert_probe,Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [insert_single,Fintype.sum_bool]
  simp only [Bool.not_true,Bool.not_false]
  ring

theorem block_single (p n : List Site) (i : Site) :
    block ν v p n (single i) = ∑ σ, ∑ τ,
      insert ν v (assign p σ) (assign n τ) (single i) :=
  block_eq ν v p n (continuous_single i)

theorem block_physicalPair (p n : List Site) (G : ℝ) (i j : Site) :
    block ν v p n (physicalPair G i j) = ∑ σ, ∑ τ,
      insert ν v (assign p σ) (assign n τ) (physicalPair G i j) :=
  block_eq ν v p n (continuous_physicalPair G i j)

theorem block_triple (p n : List Site) (i j k : Site) :
    block ν v p n (triple i j k) = ∑ σ, ∑ τ,
      insert ν v (assign p σ) (assign n τ) (triple i j k) :=
  block_eq ν v p n (continuous_triple i j k)

private theorem expand_cost (T : (Sample Site → ℝ) → ℝ)
    (hadd : ∀ {F H}, Continuous F → Continuous H → T (fun s => F s + H s) = T F + T H)
    (hmul : ∀ (c : ℝ) F, T (fun s => c * F s) = c * T F)
    (hsum : ∀ {J : Type} (t : Finset J) (F : J → Sample Site → ℝ),
      (∀ j ∈ t, Continuous (F j)) → T (fun s => ∑ j ∈ t, F j s) = ∑ j ∈ t, T (F j))
    (G : Site → Site → ℝ) (w : Dose) (A : Finset (Site × Site)) (K t : ℝ) :
    T (cost G w A K t) = t * (3 * (∑ ij ∈ near w A, w ij.1 * w ij.2 *
      T (physicalPair (G ij.1 ij.2) ij.1 ij.2)) +
      K⁻¹ * (∑ a ∈ far w A, w a.1 * w a.2.1 * w a.2.2 * T (triple a.1 a.2.1 a.2.2))) := by
  let X (ij : Site × Site) (s : Sample Site) :=
    w ij.1 * w ij.2 * physicalPair (G ij.1 ij.2) ij.1 ij.2 s
  let Y (a : Site × Site × Site) (s : Sample Site) :=
    w a.1 * w a.2.1 * w a.2.2 * triple a.1 a.2.1 a.2.2 s
  have hX (ij) (_ : ij ∈ near w A) : Continuous (X ij) :=
    continuous_const.mul (continuous_physicalPair _ _ _)
  have hY (a) (_ : a ∈ far w A) : Continuous (Y a) :=
    continuous_const.mul (continuous_triple _ _ _)
  have h₁ : Continuous (fun s => 3 * ∑ ij ∈ near w A, X ij s) :=
    continuous_const.mul (continuous_finsetSum _ hX)
  have h₂ : Continuous (fun s => K⁻¹ * ∑ a ∈ far w A, Y a s) :=
    continuous_const.mul (continuous_finsetSum _ hY)
  change T (fun s => t * (3 * (∑ ij ∈ near w A, X ij s) +
    K⁻¹ * (∑ a ∈ far w A, Y a s))) = _
  rw [hmul,hadd h₁ h₂,hmul,hmul,hsum _ X hX,hsum _ Y hY]
  simp only [X,Y,hmul]


theorem insert_cost (P N : Legs) (G : Site → Site → ℝ) (w : Dose) (A : Finset (Site × Site))
    (K t : ℝ) :
    insert ν v P N (cost G w A K t) = t *
      (3 * (∑ ij ∈ near w A, w ij.1 * w ij.2 *
        insert ν v P N (physicalPair (G ij.1 ij.2) ij.1 ij.2)) +
       K⁻¹ * (∑ a ∈ far w A, w a.1 * w a.2.1 * w a.2.2 *
        insert ν v P N (triple a.1 a.2.1 a.2.2))) :=
  expand_cost (insert ν v P N) (insert_add ν v P N) (insert_const_mul ν v P N)
    (insert_sum ν v P N) G w A K t

theorem block_cost (p n : List Site) (G : Site → Site → ℝ) (w : Dose) (A : Finset (Site × Site))
    (K t : ℝ) :
    block ν v p n (cost G w A K t) = t *
      (3 * (∑ ij ∈ near w A, w ij.1 * w ij.2 *
        block ν v p n (physicalPair (G ij.1 ij.2) ij.1 ij.2)) +
       K⁻¹ * (∑ a ∈ far w A, w a.1 * w a.2.1 * w a.2.2 *
        block ν v p n (triple a.1 a.2.1 a.2.2))) :=
  expand_cost (block ν v p n) (block_add ν v p n) (block_const_mul ν v p n)
    (block_sum ν v p n) G w A K t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

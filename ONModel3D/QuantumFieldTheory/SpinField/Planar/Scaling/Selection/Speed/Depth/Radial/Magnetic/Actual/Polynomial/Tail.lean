module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Source
import Mathlib.Tactic.Positivity

/-! Remove a common power before estimating a truncated input
or the tail of its nonlinear update. Boundedness is uniform on
the unit interval, including zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Finset Reference
open Update.Power (Pair Form extract extract_sum recover update update_form)
open Jet (curve)
open scoped Classical

variable {A : Type} {s d N n M k : ℕ}
    {P : Pair A s → Pair A s} (v : ℕ → Pair A s)

def leading (N : ℕ) (t : ℝ) : Pair A s :=
  ∑ i : Fin N, t^i.val • v i.val

theorem curve_eq (N : ℕ) (t : ℝ) : curve v N t = t • leading v N t := by
  simp only [curve,leading,smul_sum,smul_smul,pow_succ']

def tail (T : ℕ → Pair A s → Pair A s) (D N : ℕ) (t : ℝ) :=
  let M := (D+1)*N
  ∑ k ∈ range (M+1) \ range (N+1), t^(k-(N+1)) • part v T (D := D) N M k

theorem tail_eq (T : ℕ → Pair A s → Pair A s) (hT : ∀ d, Form (d+2) (T d))
    (D N : ℕ) (hD : N ≤ D) (t : ℝ) :
    pieces T D (curve v N t) -
      curve (fun n => ∑ d ∈ range n,
        extract ((n+1)^2) (n+1) (fun x => T d (curve v n x))) N t =
      t^(N+1) • tail v T D N t := by
  rw [decomposition v T hT le_rfl hD,tail,smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hk).2)
  rw [smul_smul,← pow_add,Nat.add_sub_of_le hk']

open Filter Jet
open Meet.Green (discount_pos)
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type} [NormedAddCommGroup X]
    {l : Filter ℕ} {R S : ℕ → ℕ} {q z : ℕ → ℕ → Letters A}
    {V : Panel A X S} {U : ℕ → Panel A X S}

theorem multiply (h : Tame l R q z V) (k : ℕ) :
    Tame l R q z (fun s (x : X × ℝ) i => x.2^k • V s x.1 i) := by
  obtain ⟨j,a,hj,h⟩ := h
  refine ⟨j,a,hj,fun K hK => ?_⟩
  obtain ⟨d,hd,h⟩ := h K hK
  refine ⟨d,hd,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s hs x hx i hi
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (show max ‖x.1‖ ‖x.2‖ ≤ 1 from hx)
  rw [Real.norm_eq_abs] at h₂
  refine ((hs x.1 h₁ i hi).scale (x.2^k)).mono le_rfl le_rfl le_rfl le_rfl ?_
  rw [abs_pow]
  exact mul_le_of_le_one_left (mul_pos hC (discount_pos _ _)).le (pow_le_one₀ (abs_nonneg _) h₂)

theorem leading_tame (h : ∀ i < N, Tame l R q z (U i)) :
    Tame l R q z (fun s (x : X × ℝ) j => leading (fun i => U i s x.1 j) N x.2) :=
  Tame.sum (J := univ) (U := fun (i : Fin N) s (x : X × ℝ) j => x.2^i.val • U i.val s x.1 j)
    (fun i _ => multiply (h i i.isLt) i.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end

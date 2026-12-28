module

public import UniqueCFT.Analysis.Rigidity.Arc.Local
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Complex.Basic

/-! Finite marker intertwining at the first possible nonzero degree.
Only one lower-order projection of the velocity identity is needed,
because the infinitesimal matrix kills the highest layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open UniqueCFT.Rigidity.Arc (Jet)

abbrev Column (ι : Type) (m : ℕ) := ι → Jet ℂ m
abbrev Operator (ι : Type) (m : ℕ) := Module.End (Jet ℂ m) (Column ι m)

variable {ι : Type} {m : ℕ} {D H : Operator ι m} {v f r : Column ι m}

def Infinitesimal (D : Operator ι m) : Prop :=
  ∀ v i, Jet.constant ℂ m (D v i) = 0

def TopLayer (v : Column ι m) : Prop :=
  ∀ l (h : l < m) i, Jet.truncate h.le (v i) = 0

/-- The exponential series without its constant term. -/
def evolution (D : Operator ι m) : Operator ι m :=
  ∑ j ∈ Finset.range (m+1),
    algebraMap ℂ (Jet ℂ m) (((j+1).factorial : ℂ)⁻¹) • D^(j+1)

theorem evolution_apply (h : D (D v) = 0) : evolution D v = D v := by
  rw [evolution,LinearMap.sum_apply,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp
  rintro (_|j) _ hj
  · exact False.elim (hj rfl)
  rw [LinearMap.smul_apply,show j.succ+1 = j+2 by omega,pow_add D j 2,mul_apply_eq_comp,
    pow_two,mul_apply_eq_comp,h,map_zero,smul_zero]

variable [Fintype ι]

theorem Infinitesimal.kills (hd : Infinitesimal D) (hv : TopLayer v) : D v = 0 := by
  classical
  cases m with
  | zero =>
    funext i
    rw [← Jet.zero_order (D v i),hd,map_zero]
    rfl
  | succ m =>
    have he : v = ∑ i, v i • (Pi.single i 1 : Column ι (m+1)) := by
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      · intro i _ hi
        rw [Pi.smul_apply,Pi.single_eq_of_ne hi.symm,smul_zero]
      exact fun h => False.elim (h (Finset.mem_univ _))
    rw [he,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    funext j
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    exact Jet.project_killed (hd _ j) (hv m (Nat.lt_succ_self _) i)

theorem intertwine (hd : Infinitesimal D) (hh : Infinitesimal (H-1))
    (hv : TopLayer (H v - v)) (hf : TopLayer f) (hr : TopLayer r)
    (hi : H f = evolution D (H v)) (he : D v = r) : f = r := by
  have hk := hd.kills hv
  rw [map_sub,sub_eq_zero,he] at hk
  have hm : H f = f := sub_eq_zero.mp (hh.kills hf)
  rw [hm,evolution_apply (by rw [hk]; exact hd.kills hr),hk] at hi
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end

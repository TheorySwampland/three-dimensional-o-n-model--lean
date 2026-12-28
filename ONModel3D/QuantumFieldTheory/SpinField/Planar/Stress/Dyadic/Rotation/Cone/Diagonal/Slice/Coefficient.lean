module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice.Definition
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Grouping the absolutely summable signal by signed time -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

namespace Continuation

variable {c : Table} {w z : ℂ} {x p : ℝ} {N : ℕ}

def coefficient (c : Table) (i : ℤ) (p : ℝ) : ℂ :=
  ∑' j : ℤ, (c i j : ℂ) * wave j p

def piece (c : Table) (q p : ℝ) : ℂ :=
  ∑' n : ℕ, coefficient c n p * wave n q

def flip (c : Table) (i j : ℤ) := c (-i) j

theorem flip_summable (hs : Summable (Function.uncurry c)) :
    Summable (Function.uncurry (flip c)) := by
  refine hs.comp_injective (i := fun x : ℤ × ℤ => (-x.1,x.2)) ?_
  rintro ⟨i,j⟩ ⟨m,n⟩ h
  simpa only [Prod.mk.injEq,neg_inj] using h

theorem coefficient_continuous (hs : Summable (Function.uncurry c)) (i : ℤ) :
    Continuous (coefficient c i) := by
  refine continuous_tsum (f := fun (j : ℤ) (p : ℝ) => (c i j : ℂ) * wave j p)
    (fun _ => ?_) (hs.prod_factor i).norm (fun j p => ?_)
  · unfold wave
    fun_prop
  · rw [norm_mul,norm_wave,mul_one,Complex.norm_real]
    exact le_rfl

theorem grouped (c : Table) (q p : ℝ) (i : ℤ) :
    (∑' j : ℤ, (c i j : ℂ) * wave i q * wave j p) =
      coefficient c i p * wave i q := by
  rw [coefficient,← tsum_mul_right]
  exact tsum_congr fun _ => mul_right_comm ..

theorem coefficient_summable (hs : Summable (Function.uncurry c)) (p : ℝ) :
    Summable (fun i : ℤ => coefficient c i p) := by
  refine (summable_fourier hs 0 p).prod.congr fun i => ?_
  rw [grouped,show wave i 0 = 1 by simp [wave],mul_one]

theorem piece_summable (hs : Summable (Function.uncurry c)) (q p : ℝ) :
    Summable (fun i : ℕ => coefficient c i p * wave i q) := by
  refine ((summable_fourier hs q p).prod.comp_injective
    (Nat.cast_injective (R := ℤ))).congr fun i => ?_
  exact grouped c q p i

theorem wave_reverse (i : ℤ) (q : ℝ) :
    wave i (2*Real.pi-q) = wave (-i) q := by
  rw [show 2*Real.pi-q = -q+2*Real.pi by ring,wave_period]
  unfold wave
  congr 1
  push_cast
  ring

theorem split (hs : Summable (Function.uncurry c)) (q p : ℝ) :
    fourier c q p = piece c q p + piece (flip c) (2*Real.pi-q) p - coefficient c 0 p := by
  let g := fun i : ℤ => coefficient c i p * wave i q
  have hg : Summable g := (summable_fourier hs q p).prod.congr (grouped c q p)
  have he : fourier c q p = ∑' i : ℤ, g i := by
    rw [fourier,(summable_fourier hs q p).tsum_prod]
    exact tsum_congr (grouped c q p)
  obtain ⟨hp,hn⟩ := summable_int_iff_summable_nat_and_neg.mp hg
  have h₀ : g 0 = coefficient c 0 p := by simp [g,wave]
  have ht : (∑' i : ℕ, g (-i)) = piece (flip c) (2*Real.pi-q) p := by
    refine tsum_congr fun i => ?_
    rw [wave_reverse]
    rfl
  rw [he,Summable.tsum_of_nat_of_neg hp hn,h₀,ht]
  rfl

end Continuation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end

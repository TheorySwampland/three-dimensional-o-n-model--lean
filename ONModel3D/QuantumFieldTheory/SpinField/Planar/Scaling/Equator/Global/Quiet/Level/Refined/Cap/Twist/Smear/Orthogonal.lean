module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Center
public import UniqueCFT.Analysis.Modular.Invariant

/-! Positive radial energy makes every interval average orthogonal to the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

open Thermal.Dose.Transport.Physical (Stage Heated unitRadial unit_mem disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)

variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H}
    {Ω : H} {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {m : H →L[ℂ] H} {d : ℝ} (F : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) Ω J l p)

include F h q

theorem vacuum (hd : 0 < d) (he : unitRadial J l p v = exp (-d) • v) : ⟪v,Ω⟫_ℂ = 0 := by
  let K := unitRadial J l p
  have ho : K Ω = Ω := Filtered.vacuum F q ⟨unit_mem.1,unit_mem.2.le⟩
  have hh : ⟪K v,Ω⟫_ℂ = ⟪v,K Ω⟫_ℂ := by rw [← K.adjoint_inner_right,h.adjoint]
  change K v = _ at he
  rw [ho,he,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal] at hh
  have hp : (exp (-d) : ℂ) ≠ 1 := by
    exact_mod_cast (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)).ne
  exact (mul_eq_zero.mp (show ((exp (-d) : ℂ)-1)*⟪v,Ω⟫_ℂ = 0 by
    rw [sub_mul,one_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr hp)

theorem orthogonal (hd : 0 < d) (he : unitRadial J l p v = exp (-d) • v)
    (n : ℕ) (z : ℂ) (L : ℝ) :
    ⟪Ω,cut (standard q.disk.1 q.disk.2) n z L v⟫_ℂ = 0 := by
  have hh := vacuum F h q hd he
  have ht (t : ℝ) : ⟪unitary (standard q.disk.1 q.disk.2) (-t) v,Ω⟫_ℂ = 0 := by
    have hu := (unitary (standard q.disk.1 q.disk.2) (-t)).inner_map_map v Ω
    rwa [unitary_vacuum,hh] at hu
  rw [← inner_conj_symm,cut_inner]
  simp only [ht,mul_zero,integral_zero,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Shrink
import UniqueCFT.Entropy.WordRay
import Mathlib.Tactic.Linarith

/-! The zero-energy mode belongs to every cutoff used below. This
centres the same operator that matches the requested energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate)
open Thermal.Dose.Transport.Physical
open Real (exp log)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω x y z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {r d : ℝ}

open Thermal.Dose.Transport.Physical.Quarter (Reading)

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) Ω J l p)

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

include q S in
theorem vacuum (hr : r ∈ Ioc (0:ℝ) 1) : radial J l p r Ω = Ω := by
  let I : Row.self (M (disc 1)) := ⟨1,one_mem _,star_one _⟩
  have hI : Row.quarter q.disk.1 q.disk.2 I = Ω := Scalar.test_one _ _
  have he : I.val Ω = l (log r) (I.val Ω) := (S.fixed _).symm
  have hi := shrink S.heats q hr I I he
  rw [hI] at hi
  exact hi.symm

theorem real_zero {A : VonNeumannAlgebra H} (u : Cyclic A Ω) (v : Cyclic A.commutant Ω)
    (X : Row.self A) (hx : ⟪Row.quarter u v X,Ω⟫_ℝ = 0) :
    ⟪Row.quarter u v X,Ω⟫_ℂ = 0 := by
  have he : expect Ω X.val = ⟪Row.quarter u v X,Ω⟫_ℂ := Quarter.vacuum_pair u v X.property.1
  have hh := UniqueCFT.Entropy.PulseWord.Algebra.expect_star Ω X.val
  rw [X.property.2,he,Complex.star_def] at hh
  refine Complex.ext hx ?_
  have hi := congrArg Complex.im hh
  rw [Complex.conj_im] at hi
  change (⟪Row.quarter u v X,Ω⟫_ℂ).im = 0
  linarith only [hi]

include h S in
theorem priced (hd : 0 < d) (he : unitRadial J l p z = exp (-d) • z)
    {N : ℕ} (X : Row.self (M (disc 1)))
    (hX : Row.quarter q.disk.1 q.disk.2 X - z ∈
      (Selection.Threshold.band ((unitRadial J l p).restrictScalars ℝ) (N:ℝ))ᗮ) :
    ⟪Row.quarter q.disk.1 q.disk.2 X,Ω⟫_ℂ = 0 ∧
      ∀ r ∈ Ioc (0:ℝ) 1, ‖radial J l p r (Row.quarter q.disk.1 q.disk.2 X - z)‖ ≤
        r^(N:ℝ) * ‖Row.quarter q.disk.1 q.disk.2 X - z‖ := by
  let L := Selection.Threshold.band ((unitRadial J l p).restrictScalars ℝ) (N:ℝ)
  have hΩ : unitRadial J l p Ω = exp (-0) • Ω := by
    rw [neg_zero,Real.exp_zero,one_smul]
    exact vacuum S q ⟨unit_mem.1,unit_mem.2.le⟩
  have hm : Ω ∈ L := Selection.Threshold.level_le_band (Nat.cast_nonneg N)
    (Module.End.mem_eigenspace_iff.mpr hΩ)
  refine ⟨real_zero _ _ X ?_,fun _ hr => radial_bound S h hr hX⟩
  have ht : ⟪Ω,Row.quarter q.disk.1 q.disk.2 X - z⟫_ℝ = 0 := hX _ hm
  rw [inner_sub_right,orthogonal h hΩ he hd.ne,sub_zero,real_inner_comm] at ht
  exact ht

include h S in
theorem centered (hd : 0 < d) (hz : J.act z = z)
    (he : unitRadial J l p z = exp (-d) • z) (N : ℕ) :
    ∃ X : Row.self (M (disc 1)), ⟪Row.quarter q.disk.1 q.disk.2 X,Ω⟫_ℂ = 0 ∧
      ∀ r ∈ Ioc (0:ℝ) 1, ‖radial J l p r (Row.quarter q.disk.1 q.disk.2 X - z)‖ ≤
        r^(N:ℝ) * ‖Row.quarter q.disk.1 q.disk.2 X - z‖ := by
  let L := Selection.Threshold.band ((unitRadial J l p).restrictScalars ℝ) (N:ℝ)
  let _ : FiniteDimensional ℝ L := band_dim h _
  have hp : polar (standard q.disk.1 q.disk.2) z = z := (q.flip z).symm.trans hz
  obtain ⟨X,hX⟩ := match_band q.disk.1 q.disk.2 hp L
  exact ⟨X,priced S h q hd he X hX⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end

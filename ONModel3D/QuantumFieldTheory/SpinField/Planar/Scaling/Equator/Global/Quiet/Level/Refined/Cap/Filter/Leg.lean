module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cross.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Restriction

/-! An exterior test at a reduced radius is characterized by its
pairings with arbitrary disk operators. This gives the radial heat
on its full physical quarter vector. -/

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

open Thermal.Dose.Transport.Physical.Quarter (Reading atMid mid)
open scoped Real ComplexConjugate

theorem test_dilate (S : Stage M D P Ω J C l p) (q : Reading (M (disc 1)) Ω J l p)
    (hr : r ∈ Ioc (0:ℝ) 1) {A : H →L[ℂ] H} (ha : A ∈ M (disc 1)) :
    Quarter.test q.disk.1 q.disk.2 ((l (log r)).conjStarAlgEquiv A) (π/2) =
      radial J l p r (Quarter.test q.disk.1 q.disk.2 A (π/2)) := by
  have hX := q.time _ (star_mem ha)
  have hY := q.time _ (star_mem (into S hr ha))
  have he : star ((l (log r)).conjStarAlgEquiv A) Ω = l (log r) (star A Ω) := by
    rw [← map_star,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,flow_symm,S.fixed]
  simpa only [Quarter.test,Quarter.along,atMid,mid,Complex.ofReal_div,Complex.ofReal_ofNat]
    using transfer S.heats hr hX hY he

theorem leg (S : Stage M D P Ω J C l p) (q : Reading (M (disc 1)) Ω J l p)
    (hr : r ∈ Ioc (0:ℝ) 1) {a b : H}
    (ha : Cross.Leg q.disk.1 q.disk.2 a x) (hb : Cross.Leg q.disk.1 q.disk.2 b y)
    (he : l (log r) b = a) :
    radial J l p r x = y := by
  refine Nest.unique (r := q.disk.1) (t := q.disk.2) fun A hA => ?_
  suffices h : ⟪Quarter.test q.disk.1 q.disk.2 A (π/2),radial J l p r x⟫_ℂ =
      ⟪Quarter.test q.disk.1 q.disk.2 A (π/2),y⟫_ℂ by
    simpa only [inner_conj_symm] using congrArg (fun w : ℂ => conj w) h
  rw [S.heats.radial_symmetric hr,← test_dilate S q hr hA,ha _ (into S hr hA),hb _ hA]
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,← he,LinearIsometryEquiv.symm_apply_apply,
    ← (l (log r)).inner_map_map Ω (A b),S.fixed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end

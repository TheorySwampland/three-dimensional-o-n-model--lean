module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Motion

/-! Compare the real physical band with the complex spectral cutoff.
The triangular label action still has a representative in that real band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Selection.Threshold (level band level_le_band)
open Thermal.Dose.Transport.Physical (Heated Stage unitRadial fiber value value_heat value_add
  value_smul value_real value_norm value_injective value_onto)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Module.End Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {d t : ℝ}

attribute [local instance] layer_complete

omit [CompleteSpace H] in
theorem conjugate_mem (hc : ∀ x, C.act (K x) = K (C.act x)) {x : H} (hx : x ∈ layer K d) :
    C.act x ∈ layer K d := by
  rw [mem_layer, ← hc, mem_layer.mp hx, map_smulₛₗ, Complex.conj_ofReal]

theorem part_conjugate (hc : ∀ x, C.act (K x) = K (C.act x)) (d : ℝ) (x : H) :
    part K d (C.act x) = C.act (part K d x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (conjugate_mem hc (part_mem K d x)) fun w hw => ?_
  rw [← map_sub, ← C.twice w, C.inner_eq, inner_sub_right, inner_part (conjugate_mem hc hw),
    sub_self]

section Value

variable (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

def embedding : (F).E →ₗᵢ[ℝ] H where
  toFun := V
  map_add' := value_add h I hI
  map_smul' c x := (value_smul h I hI c x).trans (Complex.coe_smul c _)
  norm_map' := value_norm h I hI

theorem value_layer {x : (F).E} : V x ∈ layer K d ↔ x ∈ level (F).heat d := by
  rw [mem_layer, level, mem_eigenspace_iff]
  change K (V x) = _ ↔ (F).heat x = _
  rw [← value_heat h I hI, ← value_smul h I hI, (value_injective h I hI).eq_iff]

theorem value_part (x : (F).E) (d : ℝ) :
    ∃ y ∈ level (F).heat d, V y = part K d (V x) := by
  have he := part_conjugate (h.real_keeps h.keeps) d (V x)
  rw [value_real] at he
  obtain ⟨y,hy⟩ := value_onto h I hI he.symm
  exact ⟨y,(value_layer h I hI).mp (hy.symm ▸ part_mem K d (V x)),hy⟩

theorem value_sublevel {x : (F).E} :
    V x ∈ sublevel K d ↔ x ∈ band (F).heat d := by
  constructor
  · intro hx
    have hl := levels_of_heated h
    choose y hy he using value_part h I hI x
    have hw : x = ∑ e ∈ (hl.finite d).toFinset, y e := by
      apply (embedding h I hI).injective
      rw [map_sum]
      change V x = ∑ e ∈ (hl.finite d).toFinset, V (y e)
      simp only [he]
      exact hl.sublevel_sum hx
    rw [hw]
    exact Submodule.sum_mem _ fun e h' =>
      level_le_band ((hl.finite d).mem_toFinset.mp h').1 (hy e)
  intro hx
  have hm : band (F).heat d ≤
      ((sublevel K d).restrictScalars ℝ).comap (embedding h I hI).toLinearMap := by
    refine iSup_le fun e y hy => ?_
    exact layer_le_sublevel e.property ((value_layer h I hI).mpr hy)
  exact hm hx

end Value

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

include S h

theorem bend_real (ht : 0 ≤ t) (x : H) :
    C.act (bend J l p t x) = bend J l p t (C.act x) := by
  rw [bend_apply, bend_apply, S.commute_scale, J.push_apply, S.commute_flip,
    h.real_keeps (S.heat t ht), S.commute_flip, J.push_apply]

theorem bend_band {x : (fiber h I hI).E} (hx : x ∈ band (fiber h I hI).heat d) (ht : 0 ≤ t) :
    ∃ y ∈ band (fiber h I hI).heat d, value h I hI y = bend J l p t (value h I hI x) := by
  have he := bend_real S h ht (value h I hI x)
  rw [value_real] at he
  obtain ⟨y,hy⟩ := value_onto h I hI he
  refine ⟨y,(value_sublevel h I hI).mp ?_,hy⟩
  rw [hy]
  exact bend_sublevel S.heats (levels_of_heated h) ((value_sublevel h I hI).mpr hx) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end

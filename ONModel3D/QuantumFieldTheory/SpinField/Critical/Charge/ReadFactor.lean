module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.External

/-! Read a monomial at connected pins and at a single unconstrained
source variable. The four displayed local factors follow by addition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι Ω : Type} [DecidableEq ι]
variable {R U : Finset ι} {x y X Y h : ι}

theorem factor_attached {s : Finset ι} (hu : s ⊆ U) (hr : s ⊆ R) (c : ℝ)
    (z : ι → ℝ) (H : Finset ι → Ω → ℂ) (ω : Ω) :
    factor R U (monomial s c) z H ω = (c : ℂ) * H s ω := by
  rw [factor_monomial hu,Finset.sdiff_eq_empty_iff_subset.mpr hr]
  simp

theorem factor_extra {s : Finset ι} (hu : insert h s ⊆ U) (hr : s ⊆ R) (hh : h ∉ R)
    (c : ℝ) (z : ι → ℝ) (H : Finset ι → Ω → ℂ) (ω : Ω) :
    factor R U (monomial (insert h s) c) z H ω =
      (c : ℂ) * (H (insert h s) ω * z h) := by
  rw [factor_monomial hu,Finset.insert_sdiff_of_notMem _ hh,
    Finset.sdiff_eq_empty_iff_subset.mpr hr]
  simp

theorem factor_longField (ux : x ∈ U) (uy : y ∈ U) (rx : x ∈ R) (ry : y ∈ R)
    (a b : ℝ) (z : ι → ℝ) (H : Finset ι → Ω → ℂ) (ω : Ω) :
    factor R U (longField x y a b) z H ω =
      (a : ℂ) * H {x} ω + (b : ℂ) * H {y} ω := by
  rw [longField,factor_add,
    factor_attached (Finset.singleton_subset_iff.mpr ux) (Finset.singleton_subset_iff.mpr rx),
    factor_attached (Finset.singleton_subset_iff.mpr uy) (Finset.singleton_subset_iff.mpr ry)]

theorem factor_posSource (ux : x ∈ U) (uy : y ∈ U) (uh : h ∈ U)
    (rx : x ∈ R) (ry : y ∈ R) (rh : h ∉ R)
    (c : ℝ) (z : ι → ℝ) (H : Finset ι → Ω → ℂ) (ω : Ω) :
    factor R U (posSource x y h c) z H ω =
      H {x} ω + H {y} ω + (c : ℂ) * (H {h} ω * z h) := by
  rw [posSource,factor_add,factor_longField ux uy rx ry,
    factor_monomial (Finset.singleton_subset_iff.mpr uh)]
  have hs : Disjoint ({h} : Finset ι) R := Finset.disjoint_singleton_left.mpr rh
  simp [Finset.sdiff_eq_self_of_disjoint hs]

theorem factor_negSource (ux : x ∈ U) (uy : y ∈ U) (uh : h ∈ U)
    (rx : x ∈ R) (ry : y ∈ R) (rh : h ∉ R)
    (c : ℝ) (z : ι → ℝ) (H : Finset ι → Ω → ℂ) (ω : Ω) :
    factor R U (negSource x y h c) z H ω =
      H {h,x} ω * z h + H {h,y} ω * z h + (c : ℂ) * H {x,y} ω := by
  have hx := Finset.singleton_subset_iff.mpr ux
  have hy := Finset.singleton_subset_iff.mpr uy
  have hx' := Finset.singleton_subset_iff.mpr rx
  have hy' := Finset.singleton_subset_iff.mpr ry
  rw [negSource,factor_add,factor_add,factor_extra (Finset.insert_subset uh hx) hx' rh,
    factor_extra (Finset.insert_subset uh hy) hy' rh,
    factor_attached (Finset.insert_subset ux hy) (Finset.insert_subset rx hy')]
  simp

theorem factor_bond (ux : x ∈ U) (uy : y ∈ U) (uX : X ∈ U) (uY : Y ∈ U)
    (rx : x ∈ R) (ry : y ∈ R) (rX : X ∈ R) (rY : Y ∈ R)
    (a b c : ℝ) (z : ι → ℝ) (H : Finset ι → Ω → ℂ) (ω : Ω) :
    factor R U (bond x y X Y a b c) z H ω =
      (a : ℂ) * H {x,X} ω + (a : ℂ) * H {y,Y} ω +
        ((b : ℂ) * H {x,Y} ω + (b : ℂ) * H {X,y} ω) +
        ((c : ℂ) * H {x,y} ω + (c : ℂ) * H {X,Y} ω) := by
  have hp {i j : ι} (hi : i ∈ U) (hj : j ∈ U) (hi' : i ∈ R) (hj' : j ∈ R) (a : ℝ) :=
    factor_attached (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
      (Finset.insert_subset hi' (Finset.singleton_subset_iff.mpr hj')) a z H ω
  simp only [bond,factor_add,hp ux uX rx rX,hp uy uY ry rY,hp ux uY rx rY,hp uX uy rX ry,
    hp ux uy rx ry,hp uX uY rX rY]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Index every lattice table in a product of compact observation
windows. Windows may have different physical centers and widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

open Critical Collision Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {m : ℕ} {K : Fin m → Set (Point 2)}

/-- A finite injective enumeration. Its range can contain unused
tables, whose coefficients will be zero. -/
structure Grid (K : Fin m → Set (Point 2)) where
  n : ℕ
  site : Fin m → Point 2 → Site
  measurable : ∀ i, Measurable (site i)
  label : Fin n → Fin m → Site
  unique : Function.Injective label
  cover : ∀ x : Position m, (∀ i, x i ∈ K i) →
    ∃ j, label j = fun i => site i (x i)

theorem grid (hK : ∀ i, IsCompact (K i)) (a : Spacing)
    (F : Fin m → Point 2 → Point 2) (hF : ∀ i, Continuous (F i)) :
    ∃ T : Grid K, T.site = fun i x => Collision.cell a (F i x) := by
  classical
  have hb (i : Fin m) : ∃ N : ℕ, ∀ x ∈ K i, Collision.cell a (F i x) ∈ box N := by
    obtain ⟨B,hB⟩ := ((hK i).image ((hF i).norm)).bddAbove
    refine ⟨⌈(B+a.val)/a.val⌉₊,fun x hx => Critical.mem_box_norm.mpr ?_⟩
    have he := norm_le_norm_sub_add (rounded a (F i x)) (F i x)
    have hd := rounded_dist a (F i x)
    have hn : ‖latticePoint a.val (Collision.cell a (F i x))‖ ≤ B+a.val := by
      rw [dist_eq_norm] at hd
      change ‖rounded a (F i x)‖ ≤ B+a.val
      have h : ‖F i x‖ ≤ B := hB (mem_image_of_mem _ hx)
      linarith
    rw [Critical.norm_sample_site] at hn
    exact ((le_div_iff₀' a.property).mpr hn).trans (Nat.le_ceil _)
  choose N hN using hb
  let I := (i : Fin m) → ↥(box (N i))
  let e := (Fintype.equivFin I).symm
  refine ⟨⟨_,fun i x => Collision.cell a (F i x), fun i =>
    (measurable_cell a).comp (hF i).measurable,fun j i => (e j i).val,?_,?_⟩,rfl⟩
  · intro j k h
    exact e.injective (funext fun i => Subtype.ext (congrFun h i))
  · intro x hx
    let y : I := fun i => ⟨_,hN i _ (hx i)⟩
    exact ⟨e.symm y,by rw [e.apply_symm_apply]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

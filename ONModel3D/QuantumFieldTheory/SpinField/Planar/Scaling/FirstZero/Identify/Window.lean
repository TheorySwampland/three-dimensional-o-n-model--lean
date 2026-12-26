module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A smooth plateau covering the support absorbs the negative part
of a signed test. Both resulting windows stay inside the given open
set, including the case of empty support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical QFTInfra.Foundation

theorem decompose {D : Set (Point 2)} (ho : IsOpen D) {f : RealTest}
    (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ D) :
    ∃ u v : RealTest, Local.Inside D u ∧ Local.Inside D v ∧ f = u - v := by
  obtain ⟨V,hV,hfV,hVD,hc⟩ := exists_open_between_and_isCompact_closure hf.isCompact ho hs
  obtain ⟨χ,hd,hr,hχ,he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV (isClosed_tsupport _) hfV
  have ht : tsupport χ = closure V := congrArg closure hχ
  have hcompact : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rwa [ht]
  let M := SchwartzMap.seminorm ℝ 0 0 f
  let v : RealTest := M • hcompact.toSchwartzMap hd
  have hv : Local.Inside D v := by
    refine ⟨⟨hcompact.smul_left (f := fun _ => M), fun x =>
      mul_nonneg (apply_nonneg _ f) (hr (Set.mem_range_self x)).1⟩, ?_⟩
    exact (tsupport_smul_subset_right (fun _ => M) χ).trans (ht.subset.trans hVD)
  refine ⟨f+v,v,⟨⟨hf.add hv.1.1,?_⟩,(tsupport_add ⇑f ⇑v).trans
    (Set.union_subset hs hv.2)⟩,hv,(add_sub_cancel_right f v).symm⟩
  intro x
  rw [add_apply]
  by_cases hx : f x = 0
  · rw [hx,zero_add]
    exact hv.1.2 x
  have hvx : v x = M := by
    change M * χ x = M
    rw [(he x).mp (subset_closure hx), mul_one]
  rw [hvx,add_comm]
  exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (SchwartzMap.norm_le_seminorm ℝ f x))

theorem project_compact {f : SpinTest 2} (hf : HasCompactSupport ⇑f) (i : Fin 2) :
    HasCompactSupport ⇑(projectTest (N := 2) i f) :=
  hf.comp_left (g := fun x : SpinSpace 2 => x i) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

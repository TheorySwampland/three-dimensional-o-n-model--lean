module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A compact exhaustion of an open observation region by smooth
masks. Every masked spin test is dominated by the original pointwise
and agrees with it on a growing compact subset. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary.Mask

open Critical Filter QFTInfra.Foundation

variable {U K : Set (Point 2)}

theorem compact (h : IsOpen U) (hK : IsCompact K) (hs : K ⊆ U) (f : SpinTest 2) :
    ∃ g : SpinTest 2, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ U ∧
      (∀ x, ‖g x‖ ≤ ‖f x‖) ∧ ∀ x ∈ K, g x = f x := by
  obtain ⟨V,hV,hKV,hVU,hc⟩ := exists_open_between_and_isCompact_closure hK h hs
  obtain ⟨χ,hd,hr,hχ,he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have ht : tsupport χ = closure V := congrArg closure hχ
  have hb : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rwa [ht]
  have hm : HasCompactSupport (fun x => χ x • f x) := hb.smul_right
  refine ⟨hm.toSchwartzMap (hd.smul (f.smooth ⊤)),hm,
    (tsupport_smul_subset_left χ ⇑f).trans (ht.subset.trans hVU),?_,?_⟩
  · intro x
    have hx := hr (Set.mem_range_self x)
    change ‖χ x • f x‖ ≤ ‖f x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  intro x hx
  change χ x • f x = f x
  rw [(he x).mp hx,one_smul]

theorem exhaust (h : IsOpen U) (f : SpinTest 2) :
    ∃ g : ℕ → SpinTest 2,
      (∀ n, HasCompactSupport ⇑(g n) ∧ tsupport ⇑(g n) ⊆ U ∧ ∀ x, ‖g n x‖ ≤ ‖f x‖) ∧
      ∀ x ∈ U, ∀ᶠ n in atTop, g n x = f x := by
  let _ := h.locallyCompactSpace
  let K (k : ℕ) := Subtype.val '' compactCovering U k
  have hk (k) : IsCompact (K k) :=
    (isCompact_compactCovering U k).image continuous_subtypeVal
  have hs (k) : K k ⊆ U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  choose g hc hu hm he using fun k => compact h (hk k) (hs k) f
  refine ⟨g,fun n => ⟨hc n,hu n,hm n⟩,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := exists_mem_compactCovering (⟨x,hx⟩ : U)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact he n x ⟨⟨x,hx⟩,compactCovering_subset U hn hk,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary.Mask

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Local
import Mathlib.Topology.MetricSpace.Thickening

/-! Nested open collars and the compact physical support of their finite shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Set Metric Filter UniqueCFT.Entropy
open Light (Patch Index)

theorem collar {A B : Set ℂ} (ha : Bornology.IsBounded A) (hb : IsOpen B) (hn : B.Nonempty)
    (hi : closure A ⊆ B) :
    ∃ C D : Set ℂ, IsOpen C ∧ Sweep.Window C ∧ C.Nonempty ∧ closure A ⊆ C ∧
      IsOpen D ∧ Sweep.Window D ∧ closure C ⊆ D ∧ closure D ⊆ B := by
  obtain ⟨z,hz⟩ := hn
  let K := insert z (closure A)
  have hK : IsCompact K := ha.isCompact_closure.insert z
  have hKB : K ⊆ B := insert_subset_iff.mpr ⟨hz,hi⟩
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open hb hKB
  let C := thickening (r/2) K
  let D := thickening r K
  have hKC : K ⊆ C := self_subset_thickening (half_pos hr) K
  refine ⟨C,D,isOpen_thickening,⟨isOpen_thickening.measurableSet,hK.isBounded.thickening⟩,
    ⟨z,hKC (mem_insert _ _)⟩,(subset_insert _ _).trans hKC,
    isOpen_thickening,⟨isOpen_thickening.measurableSet,hK.isBounded.thickening⟩,?_,
    (closure_thickening_subset_cthickening r K).trans hsub⟩
  exact (closure_thickening_subset_cthickening _ _).trans
    (cthickening_subset_thickening' hr (half_lt_self hr) K)

/-- Remove both visible regions from the finite layer. -/
def shell (P Q : Patch) : Patch := fun i n => Plane.layer n \ (P i n ∪ P.remove Q i n)

theorem bits_shell (P Q : Patch) (p : Index) :
    (shell P Q).bits p = Patch.total p \ (P.bits p ∪ (P.remove Q).bits p) := by
  change Plane.block p.2.2 (Plane.layer p.2.1 \ (P p.1 p.2.1 ∪ P.remove Q p.1 p.2.1)) = _
  rw [Plane.block_sdiff,Plane.block_union]

theorem outer_shell {V : Ultrafilter Index} {t : ℕ → ℝ} {C D : Set ℂ}
    (hd : IsOpen D) (hwD : Sweep.Window D) (hcl : closure C ⊆ D) (R : ℝ) :
    Light.Plane.At V t (closure C)ᶜ
      (shell (Contact.test t (fun _ => (1,0)) D)
        (Light.Recover.outside (Contact.test t (fun _ => (1,0)) (ball (0 : ℂ) R)))) := by
  let P := Contact.test t (fun _ => (1,0)) D
  let Q := Light.Recover.outside (Contact.test t (fun _ => (1,0)) (ball (0 : ℂ) R))
  have hK : IsCompact (Dᶜ ∩ closedBall (0 : ℂ) R) :=
    (isCompact_closedBall 0 R).of_isClosed_subset (hd.isClosed_compl.inter isClosed_closedBall)
      inter_subset_right
  refine ⟨_,hK,fun z hz hC => hz.1 (hcl hC),Eventually.of_forall ?_⟩
  intro p x hx
  change x ∈ shell P Q p.1 p.2.1 at hx
  obtain ⟨hLayer,hout⟩ := Finset.mem_sdiff.mp hx
  have hp : x ∉ P p.1 p.2.1 := fun h => hout (Finset.mem_union_left _ h)
  have hq : x ∉ Q p.1 p.2.1 :=
    fun h => hout (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hp⟩))
  refine ⟨fun h => hp ((fixed_test hwD _ _ _).mpr h),ball_subset_closedBall ?_⟩
  by_contra h
  exact hq (Finset.mem_sdiff.mpr
    ⟨hLayer,fun hx' => h ((fixed_test (Sweep.window_ball _ _) _ _ _).mp hx')⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end

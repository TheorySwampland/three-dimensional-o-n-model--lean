module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Result

/-! Allow every starting layer in the working interval. The construction only uses its distance from layer zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Trace (Path)
open Magnetic.Word.Survey (Sensed)
open Magnetic.Word.Cluster (rings)
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] {m B j n : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {i : ℤ}

def Covers (K : Channel (width m) A) (q C j : ℕ) :=
  ∀ i : ℤ, i.natAbs ≤ j → ∀ S ⊆ box ⌈Real.exp (j:ℝ)⌉₊,
    ∀ {I : Type} [Fintype I] (F : (↥S → A) → I → ℝ), ∀ n ≤ j, ∀ b ≤ j^q,
    Sensed K b n F → ∃ t ≤ j^C, ∃ P : Kernel (↥S → A) I, P.mass = F ∧ Path K C j t i P

theorem cover [Nonempty A] (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K) (q : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ j in atTop, Covers K q C j := by
  obtain ⟨C,hC,ha⟩ := Route.ample m (q+1)
  refine ⟨C,hC,?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with j w hj i hi S hs I _ F n hn b hb hF
  let d := Route.depth (q+1) j
  let L := Route.budget (q+1) j d
  have hd : j ≤ d := Nat.le_mul_of_pos_left _ (by omega)
  have ht := Route.pad hF (hn.trans hd)
  have hr : S ⊆ box (Probe.size (q+1) j) :=
    hs.trans (Critical.Cut.box_subset (Nat.ceil_mono (Real.exp_le_exp.mpr
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by simp)))))
  have h₁ : S ∪ rings (j^3) ∅ ⊆ box (Route.radius L d) := by
    refine union_subset (hr.trans (Critical.Cut.box_subset
      ((Route.domain (q+1) j).trans (Nat.le_add_right ..)))) ?_
    intro x hx
    obtain ⟨a,ha,_⟩ := mem_biUnion.mp hx
    exact False.elim (notMem_empty _ ha)
  have h₂ : Cluster.cost (j^3) ∅ + d*(b*(j^3+j^3)) ≤ L := by
    simp only [Cluster.cost,sum_empty,zero_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (hb.trans (Nat.pow_le_pow_right hj (Nat.le_succ _))))
  obtain ⟨r,hr',hp⟩ := Route.build w hm hc le_rfl
    ((Nat.add_le_add_right hi _).trans w.height) ht
    (fun a ha => False.elim (notMem_empty _ ha)) h₁ h₂
  refine ⟨r+1,(Nat.add_le_add_right hr' _).trans w.steps,Route.kernel ht,rfl,?_⟩
  exact Trace.Path.post ⟨hp.support.1,subset_union_left.trans hp.support.2⟩
    (Route.forget (Route.kernel ht) _) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end

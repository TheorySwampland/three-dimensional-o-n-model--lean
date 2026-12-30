module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Average
import Mathlib.Tactic.Ring

/-! The cube and color actions preserve matching on the ring
and every local likelihood check. Average the signed comparison
over the joint action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference Carrier
open Meet.Reading (project)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site site_add site_box digit)
open Carrier.Spin (carryWord)
open scoped Classical

variable {A : Type} (β : Group3 →* Equiv.Perm A)
    {m n r R : ℕ} {x z : Word A R}

theorem project_carry (g : Group3) (hm : box m ⊆ box R) (x : Word A R) :
    project hm (carryWord β g R x) = carryWord β g m (project hm x) := rfl

theorem carry_ring (g : Group3)
    (h : project (S := box R \ box r) sdiff_subset x = project sdiff_subset z) :
    project (S := box R \ box r) sdiff_subset (carryWord β g R x) =
      project sdiff_subset (carryWord β g R z) := by
  funext i
  let j : ↥(box R) := ⟨i.val, sdiff_subset i.property⟩
  let k := (digit g.1 R).symm j
  have hk : k.val ∉ box r := by
    intro hkr
    have ht : site g.1 k.val = i.val :=
      congrArg Subtype.val ((digit g.1 R).apply_symm_apply j)
    exact (mem_sdiff.mp i.property).2 (ht ▸ (site_box g.1 r _).mp hkr)
  exact congrArg (β g) (congrFun h ⟨k.val, mem_sdiff.mpr ⟨k.property, hk⟩⟩)

variable [Nonempty A]

theorem slice_carry (g : Group3) {i : Site} (hi : i ∈ box n) (hm : n + m ≤ R)
    (x : Word A R) :
    slice (site g.1 i) m (carryWord β g R x) = carryWord β g m (slice i m x) := by
  have hs {u : Site} (hu : u ∈ box n) : StatisticalMechanics.move u (box m) ⊆ box R :=
    fun _ hx => Critical.Cut.box_subset hm (translated_box_mem hu hx)
  rw [slice_energy_word (hs ((site_box _ _ _).mp hi)), slice_energy_word (hs hi)]
  funext j
  let k := (digit g.1 m).symm j
  let I := StatisticalMechanics.moveIndex i (box m) k
  let J := StatisticalMechanics.moveIndex (site g.1 i) (box m) j
  let a : ↥(box R) := ⟨I.val, hs hi I.property⟩
  let b : ↥(box R) := ⟨J.val, hs ((site_box _ _ _).mp hi) J.property⟩
  have h₁ : site g.1 k.val = j.val :=
    congrArg Subtype.val ((digit g.1 m).apply_symm_apply j)
  have h₂ : digit g.1 R a = b := Subtype.ext (by
    change site g.1 (i + k.val) = site g.1 i + j.val
    rw [site_add, h₁])
  change β g (x ((digit g.1 R).symm b)) = β g (x a)
  rw [← h₂, Equiv.symm_apply_apply]

variable {β} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {θ D η E : ℝ}

theorem Within.carry (h : Within p q m n θ x) (hp : Tier.Symmetric β p)
    (hq : Tier.Symmetric β q) (hm : n + m ≤ R) (g : Group3) :
    Within p q m n θ (carryWord β g R x) := by
  intro i hi
  obtain ⟨u, rfl⟩ := (site g.1).surjective i
  have hu := (site_box _ _ _).mpr hi
  rw [slice_carry β g hu hm, hp.mass, hq.mass]
  exact h _ hu

/-- Average of a finite table reading over both symmetry groups. -/
def symmetrize (β : Group3 →* Equiv.Perm A) (F : Word A R → ℝ) : Word A R → ℝ :=
  meanOf fun g => F ∘ carryWord β g R

omit [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem symmetrize_fixed (F : Word A R → ℝ) (g : Group3) (x : Word A R) :
    symmetrize β F (carryWord β g R x) = symmetrize β F x := by
  simp only [symmetrize, meanOf, Function.comp_apply, Tier.carry_mul]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight g) fun a => F (carryWord β a R x))

theorem Signed.average {F : Word A R → ℝ} (h : Signed p q m r n R D θ F η E)
    (hp : Tier.Symmetric β p) (hq : Tier.Symmetric β q) (hm : n + m ≤ R) :
    Signed p q m r n R D θ (symmetrize β F) η (Fintype.card Group3 * E) := by
  let L (y : Word A R) := Real.log (entries p (box R) y / entries q (box R) y)
  let f (g : Group3) (y : Word A R) := L y - F (carryWord β g R y)
  have hr (g : Group3) : Guarded (entries p (box R)) (entries q (box R))
      (project (S := box R \ box r) sdiff_subset) D (Within p q m n θ) (f g) η E := by
    have he := Guarded.reindex h (carryWord β g R) (hp.mass g _) (hq.mass g _)
      (fun _ _ => carry_ring β g) (fun _ hx => Within.carry hx hp hq hm g)
    simp only [Function.comp_def, hp.mass, hq.mass] at he
    exact he
  have he : meanOf f = fun y => L y - symmetrize β F y := by
    funext y
    have hu := meanOf_sub (f := fun _ : Group3 => L)
      (g := fun g => F ∘ carryWord β g R) y
    rw [meanOf_const] at hu
    exact hu
  have hmean := Guarded.mean hr
  rw [he] at hmean
  exact hmean

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

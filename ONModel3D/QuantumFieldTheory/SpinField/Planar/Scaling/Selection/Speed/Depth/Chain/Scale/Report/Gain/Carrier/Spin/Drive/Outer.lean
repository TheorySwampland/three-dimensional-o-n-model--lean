module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Splice.Mean

/-! Cubic permutations preserve the fibers above a fixed shell.
They also permute all translated contributions to the energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Finset MeasureTheory Reference
open Selection.Meet.Reading (project fiber)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site site_add site_box digit)
open Tier (average rotate Symmetric average_apply)
open scoped Classical

variable {A : Type} {m n : ℕ} {β : Group3 →* Equiv.Perm A}

def outerPerm (g : Group3) (m n : ℕ) : Equiv.Perm ↥(box n \ box m) :=
  (site g.1).subtypeEquiv fun i => by
    simp only [mem_sdiff,← site_box]

def outerWord (β : Group3 →* Equiv.Perm A) (g : Group3) (m n : ℕ) :
    Equiv.Perm (↥(box n \ box m) → A) :=
  Equiv.arrowCongr (outerPerm g m n) (β g)

theorem project_carry (β : Group3 →* Equiv.Perm A) (g : Group3) (m : ℕ) (x : Word A n) :
    project (sdiff_subset : box n \ box m ⊆ box n) (carryWord β g n x) =
      outerWord β g m n (project sdiff_subset x) := by
  funext i
  rfl

theorem energy_rotate (β : Group3 →* Equiv.Perm A) (g : Group3)
    (f : ∀ r, Word A r → ℝ) (x : Word A n) :
    energy (rotate β g f) n x = energy f n (carryWord β g n x) := by
  unfold energy
  refine sum_congr rfl fun r _ => Fintype.sum_equiv (digit g.1 (3*n/4)) _ _ fun u => ?_
  unfold rotate
  refine congrArg (f r.val) ?_
  funext i
  refine congrArg (fun j => β g (x j)) (Subtype.ext ?_)
  change u.val + (site g.1).symm i.val = (site g.1).symm (site g.1 u.val + i.val)
  apply (site g.1).injective
  rw [site_add,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem energy_average (β : Group3 →* Equiv.Perm A)
    (f : ∀ r, Word A r → ℝ) (x : Word A n) :
    energy (average β f) n x =
      (Fintype.card Group3:ℝ)⁻¹ * ∑ g, energy f n (carryWord β g n x) := by
  simp_rw [← energy_rotate]
  unfold energy
  simp only [average_apply,rotate]
  symm
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm,mul_sum]

variable [Fintype A]

theorem fiber_carry (β : Group3 →* Equiv.Perm A) (g : Group3) (m : ℕ)
    (x : Word A n) (F : Word A n → ℝ) :
    (∑ y : Word A n with project (sdiff_subset : box n \ box m ⊆ box n) y =
      project sdiff_subset (carryWord β g n x), F y) =
    ∑ y : Word A n with project (sdiff_subset : box n \ box m ⊆ box n) y =
      project sdiff_subset x, F (carryWord β g n y) := by
  rw [sum_filter,sum_filter]
  refine Fintype.sum_equiv (carryWord β g n).symm _ _ fun y => ?_
  obtain ⟨z,rfl⟩ := (carryWord β g n).surjective y
  rw [Equiv.symm_apply_apply,project_carry,project_carry]
  exact if_congr (outerWord β g m n).injective.eq_iff rfl rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}

theorem inside_carry (h : Symmetric β p) (g : Group3) (m : ℕ) (x : Word A n) :
    inside p (box n) (box m) (carryWord β g n x) = inside p (box n) (box m) x := by
  have ht (x : Word A n) :
      (∑ y : Word A n with project (sdiff_subset : box n \ box m ⊆ box n) y =
        project sdiff_subset x, entries p (box n) y) =
        entries p (box n \ box m) (project sdiff_subset x) :=
    fiber p.toMeasure sdiff_subset _
  rw [inside,inside,h.mass,← ht,← ht,fiber_carry β g]
  simp only [h.mass]

theorem border_carry (h : Symmetric β p) (g : Group3) (m : ℕ) (x : Word A n)
    (F : Word A n → ℝ) :
    border p (box n) (box m) F (project sdiff_subset (carryWord β g n x)) =
    border p (box n) (box m) (fun y => F (carryWord β g n y)) (project sdiff_subset x) := by
  rw [border,border,fiber_carry β g]
  simp only [inside_carry h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

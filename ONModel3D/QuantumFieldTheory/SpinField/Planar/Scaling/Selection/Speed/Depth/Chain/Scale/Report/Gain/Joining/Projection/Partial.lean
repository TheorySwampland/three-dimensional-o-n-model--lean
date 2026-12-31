module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Posterior

/-! Reading a finite potential on the original fine word. The same
translated crop gives its integrated bound and its Hilbert space tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Trial (Joint)
open Draw (Tape Cell)
open Real (exp log)
open scoped Classical

open Meet.Restart.Layer (translate)
open Feedback (summed)

variable {A : Type} [Nonempty A] {R n k : ℕ} {i : Site}
    {F : ∀ j, Word A j → ℝ} {d D : ℝ}

theorem partial_crop (h : StatisticalMechanics.move i (box n) ⊆ box R) (F : ∀ j, Word A j → ℝ)
    (x : Word A R) :
    Reflect.partialField F n (Reference.shift i (Carrier.extend x)) =
      partialWord F n (crop h x) := by
  unfold Reflect.partialField partialWord
  rw [← sum_attach]
  refine sum_congr rfl fun a _ => congrArg (F a.val) (funext fun z => ?_)
  have hz := Critical.Cut.box_subset (Nat.lt_succ_iff.mp (mem_range.mp a.property)) z.property
  change Carrier.extend x (i+z.val) = _
  rw [Carrier.extend,dite_eq_left (h ((StatisticalMechanics.mem_move i z.val).mpr hz))]
  rfl

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}

omit [Nonempty A] in
theorem crop_norm (hh : Homogeneous p) (h : StatisticalMechanics.move i (box n) ⊆ box R)
    (hk : 1 ≤ k) (hd : 0 < d) (hf : Decays p k d D F) :
    NormLE p k D ((Hilbert.tests p).expand (box R) (partialWord F n ∘ crop h)) := by
  rw [expand_crop hh h,partial_expand]
  refine NormLE.shift (NormLE.mono ?_ (Feedback.layer_total hd hf (range (n+1)))) hh i
  exact norm_finset (B := layer_size p k F) (U := fun j => (Hilbert.tests p).expand (box j) (F j))
    (range (n+1)) hk fun _ _ => ⟨Transport.expand_memLp ..,le_rfl⟩

omit [Nonempty A] in
theorem crop_tail (hh : Homogeneous p) (h : StatisticalMechanics.move i (box n) ⊆ box R)
    (hk : 2 ≤ k) (hd : 0 < d) (hf : Decays p k d D F) :
    NormLE p k (D*exp (-(d*((n+1:ℕ):ℝ))))
      (translate hh i (summed p F) -
        (Hilbert.tests p).expand (box R) (partialWord F n ∘ crop h)) := by
  rw [expand_crop hh h,partial_expand,← map_sub]
  exact (layers_tail hk hd hf (n+1)).shift hh i

variable {Ω Θ B : Type} [Fintype Ω] [Fintype Θ] [MeasurableSpace B]
    {q : Letters B} {R' : ℕ} {J : Joint Ω Θ A B R' R}

theorem partial_moment (he : J.Exact p q) (hh : Homogeneous p)
    (hp : ∀ S x, 0 < entries p S x) (h : StatisticalMechanics.move i (box n) ⊆ box (8*R'))
    (hk : 1 ≤ k) (hd : 0 < d) (hf : Decays p k d D F) :
    Moment J.Q k D (fun x => Reflect.partialField F n (Reference.shift i (Carrier.extend (J.X x)))) := by
  have hu := (crop_norm hh h hk hd hf).word hk hp
  refine ⟨hu.nonneg,?_⟩
  simp_rw [partial_crop h]
  exact (he.fine_mean (fun y => |partialWord F n (crop h y)|^k)).trans_le hu.bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end

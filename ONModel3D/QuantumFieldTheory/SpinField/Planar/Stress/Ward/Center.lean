module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Ball

/-! Radial representatives of one interior magnetic point and of a stress
component paired with a central magnetic point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial Stress.Geometry
open Plane (Inside localState inner_localState)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n m : ℕ} {x : Config 2 n} {u : Point 2}

private theorem append_flip {α : Type} (f : Fin m → α) (g : Fin n → α) :
    Fin.append f g ∘ finAddFlip = Fin.append g f := by
  funext i
  cases i using Fin.addCases <;> simp

theorem inner_local_left (hg : G.IsConformal (fun _ => Δ)) (l : Fin m → Fin 2 ⊕ Tensor)
    {y : Config 2 m} (hy : Inside y) (r : Fin n → Fin 2) (hx : Good x) :
    ⟪localState hg l y, state G Δ r x⟫_ℝ =
      radialFactor Δ x *
        G (m+n) (Fin.append l (.inl ∘ r)) (Fin.append y (inversion ∘ x)) := by
  have h := Conservation.reindex hg.permutation (Fin.append (.inl ∘ r) l) (hy.joint hx)
    finAddFlip
  rw [append_flip, append_flip] at h
  rw [inner_localState hg _ hy _ hx, h]

private theorem append_one {α : Type} (a : α) (y : Fin n → α) :
    Fin.append ![a] y = Fin.cons a y ∘ finCongr (Nat.add_comm 1 n) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Function.comp_apply, Fin.append_left]
    fin_cases i
    rfl
  | right i =>
    have he : finCongr (Nat.add_comm 1 n) (Fin.natAdd 1 i) = i.succ := by
      apply Fin.ext
      simp
    rw [Function.comp_apply, Fin.append_right, he, Fin.cons_succ]

theorem single_inside (hu : radius u < 1) : Inside ![u] := by
  refine ⟨Function.injective_of_subsingleton _, fun i => ?_⟩
  fin_cases i
  exact hu

theorem double_inside (hu : u ≠ 0) (hr : radius u < 1) : Inside ![u, 0] := by
  refine ⟨Matrix.injective_pair_iff_ne.mpr hu, fun i => ?_⟩
  fin_cases i
  · exact hr
  simp [radius]

theorem single_distinct (hu : radius u < 1) (hx : Good x) :
    Function.Injective (Fin.cons u (inversion ∘ x)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, Insertion.Radial.inv_injective.comp hx.1⟩
  rintro ⟨j,hj⟩
  exact (hu.trans ((hx.word (fun _ => 0)).outside j)).ne (congrArg radius hj.symm)

theorem double_distinct (hu : u ≠ 0) (hr : radius u < 1) (hx : Good x) :
    Function.Injective (Fin.cons u (Fin.cons (0 : Point 2) (inversion ∘ x))) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, single_distinct (by simp [radius]) hx⟩
  rintro ⟨j,hj⟩
  cases j using Fin.cases with
  | zero => exact hu hj.symm
  | succ j => exact (Fin.cons_injective_iff.mp (single_distinct hr hx)).1 ⟨j,hj⟩

def magneticState (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2) (u : Point 2) :
    Space G Δ := localState hg ![.inl i] ![u]

def jointState (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2) (A : Tensor)
    (u : Point 2) : Space G Δ := localState hg ![.inr A, .inl i] ![u, 0]

theorem magneticState_inner (hg : G.IsConformal (fun _ => Δ))
    (i : Fin 2) (l : Fin n → Fin 2) (hu : radius u < 1) (hx : Good x) :
    ⟪magneticState hg i u, state G Δ l x⟫_ℝ = magnet G Δ i l u x := by
  rw [magneticState, inner_local_left hg _ (single_inside hu) l hx, append_one, append_one]
  exact congrArg (radialFactor Δ x * ·) (Conservation.reindex hg.permutation _
    (single_distinct hu hx) (finCongr (Nat.add_comm 1 n)))

theorem jointState_inner (hg : G.IsConformal (fun _ => Δ))
    (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) (hu : u ≠ 0) (hr : radius u < 1)
    (hx : Good x) :
    ⟪jointState hg i A u, state G Δ l x⟫_ℝ = correlator G Δ i l A u x := by
  rw [jointState, inner_local_left hg _ (double_inside hu hr) l hx, append_two, append_two]
  exact congrArg (radialFactor Δ x * ·) (Conservation.reindex hg.permutation _
    (double_distinct hu hr hx) (finCongr (Nat.add_comm 2 n)))

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

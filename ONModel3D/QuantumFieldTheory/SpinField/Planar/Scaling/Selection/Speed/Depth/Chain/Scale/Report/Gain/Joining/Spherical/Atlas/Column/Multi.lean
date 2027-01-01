module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Average

/-! Replace finitely many magnetic legs one at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Column
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}


variable {n : ℕ}

open Function

theorem replace_all {A B : Type} {v : Fin n → B} {w : Fin n → A → B}
    {f : (Fin n → B) → ℝ} {P : ℝ → Prop}
    (h : ∀ Y i, (∀ x, P (f (update Y i (w i x)))) → P (f (update Y i (v i))))
    (hw : ∀ x : Fin n → A, P (f fun i => w i (x i))) [Nonempty A] : P (f v) := by
  have hu (S : Finset (Fin n)) :
      ∀ x : Fin n → A, P (f fun i => if i ∈ S then v i else w i (x i)) := by
    induction S using Finset.induction_on with
    | empty => simpa using hw
    | @insert j S hj ih =>
      intro x
      let Y := fun i => if i ∈ S then v i else w i (x i)
      have he : (fun i => if i ∈ insert j S then v i else w i (x i)) = update Y j (v j) := by
        funext i
        by_cases hi : i = j <;> simp [hi,Y]
      rw [he]
      apply h
      intro a
      have hg : update Y j (w j a) =
          fun i => if i ∈ S then v i else w i (update x j a i) := by
        funext i
        by_cases hi : i = j <;> simp [hi,hj,Y]
      rw [hg]
      exact ih _
  simpa using hu Finset.univ (fun _ => Classical.arbitrary A)

abbrev Positive := {e : Freq // 0 < e.val}

instance : Nonempty Positive := ⟨⟨⟨1,zero_le_one,le_rfl⟩,one_pos⟩⟩

namespace Kit

variable (t : Kit F u Δ η) (a : Fin n → Fin 2) {f : (Fin n → Mass F u) → ℝ}
    (hf : ∀ Y i, Tested (fun z => f (update Y i z)))

include hf

theorem vanish (hw : ∀ e : Fin n → Positive,
    f (fun i => t.mode (a i) (e i).val Δ) = 0) :
    f (fun i => t.first (a i)) = 0 :=
  replace_all (f := f) (P := fun y => y = 0)
    (w := fun i (e : Positive) => t.mode (a i) e.val Δ)
    (fun Y i h => t.endpoint _ (hf Y i) fun e he => h ⟨e,he⟩) hw

theorem lower {C : ℝ} (hw : ∀ x : Fin n → Points 1, (∀ i, Good t.q (x i)) →
    C ≤ f (fun i => t.seed (a i) (x i))) : C ≤ f (fun i => t.first (a i)) := by
  let _ : Nonempty {x : Points 1 // Good t.q x} := ⟨⟨0,
    Initial.good _ (Function.injective_of_subsingleton _) (by simp [t.layout.inner.le])⟩⟩
  exact replace_all (f := f) (P := fun y => C ≤ y)
    (w := fun i (x : {x : Points 1 // Good t.q x}) => t.seed (a i) x.val)
    (fun Y i h => t.average _ (hf Y i) fun x hx => h ⟨x,hx⟩)
    (fun x => hw (fun i => (x i).val) (fun i => (x i).property))

end Kit
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end

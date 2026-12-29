module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Punctured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Approach

/-! Convergent finite reading tables furnish linear endomorphisms of the common all-moment test space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion

variable {ι : Type*} {e : Estimates hk} {w : ℕ → Density ι e}
    {S : ℕ → Finset Site} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem Strong.sub {u v : ℕ → regular hk} {f g : regular hk}
    (h : Strong hk u f) (k : Strong hk v g) : Strong hk (u - v) (f - g) := by
  have he := h.plus (k.scaled (-1))
  rw [neg_one_smul ℝ v,neg_one_smul ℝ g,← sub_eq_add_neg,← sub_eq_add_neg] at he
  exact he

theorem Strong.unique {u : ℕ → regular hk} {f g : regular hk}
    (h : Strong hk u f) (k : Strong hk u g) : f = g :=
  Subtype.ext (tendsto_nhds_unique h.hilbert k.hilbert)

theorem strong_of_close {u v : ℕ → regular hk} {f : regular hk}
    (hc : Close u v) (h : Strong hk v f) : Strong hk u f := by
  have hu : Strong hk (u-v) 0 := by
    intro p hp
    simpa only [sub_zero,stageWeight,pow_zero,one_mul,moment] using (hc p hp 0).tendsto_atTop_zero
  simpa only [sub_add_cancel,zero_add] using hu.plus h

def Predicts (w : ℕ → Density ι e) (S : ℕ → Finset Site)
    (T : (ι →₀ ℕ) → Module.End ℝ (regular hk)) : Prop :=
  ∀ d f, Strong hk (fun n => read (w n) (S n) f d) (T d f)

theorem Predicts.approaches (h : Predicts w S T) : Approaches w S T :=
  fun d f => (h d f).hilbert

theorem predicts_of_close (h : ∀ d f,
    Close (fun n => read (w n) (S n) f d) (fun _ => T d f)) : Predicts w S T :=
  fun d f => strong_of_close (h d f) (Strong.fixed _)

theorem predicts_of_exists (h : ∀ d f,
    ∃ g, Strong hk (fun n => read (w n) (S n) f d) g) :
    ∃ U, Predicts w S U := by
  choose g hg using h
  let U : (ι →₀ ℕ) → Module.End ℝ (regular hk) := fun d => {
    toFun := g d
    map_add' := fun f z => (hg d _).unique <| by
      simpa only [Insertion.read,map_add] using! (hg d f).plus (hg d z)
    map_smul' := fun r f => (hg d _).unique <| by
      simpa only [Insertion.read,map_smul,RingHom.id_apply] using! (hg d f).scaled r }
  exact ⟨U,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

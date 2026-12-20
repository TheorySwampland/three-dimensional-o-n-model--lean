module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
public import NonzeroQFT.TorusLowTemperatureDyadic

/-! Geometric dissemination of a maximum on a dyadic torus. The same
sequence of site maps acts on every real component of a vector shift.
Only the lattice geometry is taken from the finite Ising torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Dissemination

variable {k : ℕ} {A : Type*}

abbrev Fields (A : Type*) (k : ℕ) := A → DyadicTorus k → ℝ

def indexed (h : Fields A k) (g : DyadicTorus k → DyadicTorus k) : Fields A k :=
  fun a => isingTorusIndexedField (h a) g

def Maximal (J : Fields A k → ℝ) (h : Fields A k) (g : DyadicTorus k → DyadicTorus k) : Prop :=
  ∀ f, J (indexed h f) ≤ J (indexed h g)

def Polarizes (J : Fields A k → ℝ) : Prop :=
  ∀ (i : Fin 3) (t : DyadicTorus k) (h : Fields A k),
    2 * J h ≤ J (fun a => isingTorusPolarizeLowerAt i t (h a)) +
      J (fun a => isingTorusPolarizeUpperAt i t (h a))

variable {J : Fields A k → ℝ} {h : Fields A k} {g : DyadicTorus k → DyadicTorus k}

theorem exists_maximal (J : Fields A k → ℝ) (h : Fields A k) : ∃ g, Maximal J h g := by
  classical
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ (fun g => J (indexed h g))
    Finset.univ_nonempty
  exact ⟨g,fun f => hg f (Finset.mem_univ _)⟩

theorem Maximal.lower (hm : Maximal J h g) (hp : Polarizes J) (i : Fin 3) (t : DyadicTorus k) :
    Maximal J h (isingTorusPolarizeLowerIndexAt i t g) := by
  have he := hp i t (indexed h g)
  have hl : indexed h (isingTorusPolarizeLowerIndexAt i t g) =
      fun a => isingTorusPolarizeLowerAt i t (indexed h g a) :=
    funext fun a => isingTorusIndexedField_polarizeLowerIndexAt i t (h a) g
  have hu : indexed h (isingTorusPolarizeUpperIndexAt i t g) =
      fun a => isingTorusPolarizeUpperAt i t (indexed h g a) :=
    funext fun a => isingTorusIndexedField_polarizeUpperIndexAt i t (h a) g
  rw [← hl,← hu] at he
  intro f
  linarith only [he,hm f,hm (isingTorusPolarizeUpperIndexAt i t g)]

theorem Maximal.fill_axis (hm : Maximal J h g) (hp : Polarizes J)
    (sizes : Fin 3 → ℕ) (i : Fin 3)
    (hbox : ∀ a, IsingTorusDisseminatedBox (Function.update sizes i 1) (indexed h g a))
    (n : ℕ) (hn : n ≤ k+2) :
    ∃ f, Maximal J h f ∧
      ∀ a, IsingTorusDisseminatedBox (Function.update sizes i (2^n)) (indexed h f a) := by
  induction n with
  | zero => simpa using (show ∃ f, Maximal J h f ∧
      ∀ a, IsingTorusDisseminatedBox (Function.update sizes i 1) (indexed h f a) from ⟨g,hm,hbox⟩)
  | succ n ih =>
    obtain ⟨f,hf,hb⟩ := ih (by omega)
    let t : DyadicTorus k := isingTorusBlockShift i (2^n)
    refine ⟨_,hf.lower hp i t, fun a => ?_⟩
    rw [indexed,isingTorusIndexedField_polarizeLowerIndexAt,pow_succ',show t =
      isingTorusBlockShift i (2^n) from rfl]
    exact isingTorusDisseminatedBox_double sizes i (2^n) (by positivity)
      (Nat.pow_le_pow_right (by decide) (by omega)) _ (hb a)

theorem fill_coordinates (hp : Polarizes J) (h : Fields A k) (s : Finset (Fin 3)) :
    ∃ g, Maximal J h g ∧
      ∀ a, IsingTorusDisseminatedBox (isingTorusCompletedBoxSides k s) (indexed h g a) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨g,hg⟩ := exists_maximal J h
    refine ⟨g,hg,fun a => ?_⟩
    have he : isingTorusCompletedBoxSides k (∅ : Finset (Fin 3)) = fun _ => 1 := by
      funext j
      simp [isingTorusCompletedBoxSides]
    rw [he]
    exact isingTorusDisseminatedBox_one _
  | @insert i s hi ih =>
    obtain ⟨g,hg,hb⟩ := ih
    let sizes := isingTorusCompletedBoxSides k s
    have he : Function.update sizes i 1 = sizes := by
      funext j
      by_cases hj : j = i <;> simp [sizes,isingTorusCompletedBoxSides,hi,hj]
    have he' : isingTorusCompletedBoxSides k (insert i s) =
        Function.update sizes i (2^(k+2)) := by
      funext j
      by_cases hj : j = i <;> simp [sizes,isingTorusCompletedBoxSides,hj]
    rw [he']
    exact hg.fill_axis hp sizes i (by rw [he]; exact hb) (k+2) le_rfl

theorem le_zero_shift (hp : Polarizes J) (hc : ∀ c : A → ℝ, J (fun a _ => c a) = J 0)
    (h : Fields A k) : J h ≤ J 0 := by
  obtain ⟨g,hg,hb⟩ := fill_coordinates hp h Finset.univ
  have he : indexed h g = fun a _ => indexed h g a 0 := by
    funext a x
    apply hb
    intro i
    simpa [isingTorusCompletedBoxSides] using ZMod.val_lt (x i)
  have hi : J h ≤ J (indexed h g) := hg id
  rw [he,hc] at hi
  exact hi

end Dissemination

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

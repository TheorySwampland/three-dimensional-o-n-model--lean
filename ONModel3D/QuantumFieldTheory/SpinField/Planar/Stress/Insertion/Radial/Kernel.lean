module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! The pure magnetic part of the mixed kernel inherits smoothness,
reindexing, and all scalar primary transformation laws. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {m n : ℕ}

def spin (G : ScalarStressKernel 2 (Fin 2)) :
    (m : ℕ) → (Fin m → Fin 2) → Config 2 m → ℝ :=
  fun m a => G m (.inl ∘ a)

theorem conformal_spin (hc : G.IsConformal (fun _ => Δ)) : Conformal (N := 2) (spin G) Δ := by
  intro a l x hx
  obtain ⟨hs, hi⟩ := hc.primary a (.inl ∘ l) x hx
  constructor
  · intro Q b r hQ hr
    have h := hs Q b r hQ hr
    change spin G a l (fun i => r • Q.mulVec (x i) + b) =
      r ^ (-(∑ _ : Fin a, Δ)) * spin G a l x at h
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_mul]
      using h
  · intro hn
    exact hi hn

theorem shift_spin (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (v : Point 2) :
    spin G n l (fun i => x i + v) = spin G n l x := by
  simpa using (conformal_spin hc n l x hx).1 1 v 1 (by simp) one_pos

theorem reindex (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (e : Fin m ≃ Fin n) :
    spin G m (l ∘ e) (x ∘ e) = spin G n l x := by
  exact Conservation.reindex hc.permutation (.inl ∘ l) hx e

theorem map_append {α β : Type} (f : α → β) (x : Fin m → α) (y : Fin n → α) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext i
  cases i using Fin.addCases <;> simp

theorem append_two {α : Type} (a b : α) (y : Fin n → α) :
    Fin.append ![a,b] y = Fin.cons a (Fin.cons b y) ∘ finCongr (Nat.add_comm 2 n) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Function.comp_apply, Fin.append_left]
    fin_cases i <;> rfl
  | right i =>
    have he : finCongr (Nat.add_comm 2 n) (Fin.natAdd 2 i) = i.succ.succ := by
      apply Fin.ext
      simp
    rw [Function.comp_apply, Fin.append_right, he, Fin.cons_succ, Fin.cons_succ]

theorem spin_append_two (hc : G.IsConformal (fun _ => Δ))
    (i j : Fin 2) (l : Fin n → Fin 2) (x y : Point 2) (z : Config 2 n)
    (hd : Function.Injective (Fin.append ![x, y] z)) :
    spin G (2+n) (Fin.append ![i,j] l) (Fin.append ![x,y] z) =
      G (n+2) (Fin.cons (.inl i) (Fin.cons (.inl j) (.inl ∘ l))) (Fin.cons x (Fin.cons y z)) := by
  rw [append_two] at hd
  have hx := hd.of_comp_right (finCongr (Nat.add_comm 2 n)).surjective
  have hu := append_two i j l
  have hre := reindex hc (Fin.cons i (Fin.cons j l)) hx (finCongr (Nat.add_comm 2 n))
  rw [← hu, ← append_two x y z] at hre
  simpa only [spin, Fin.comp_cons] using hre

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

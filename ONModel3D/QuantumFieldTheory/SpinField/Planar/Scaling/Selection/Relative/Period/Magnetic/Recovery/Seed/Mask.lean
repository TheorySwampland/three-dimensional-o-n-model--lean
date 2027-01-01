module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Tiling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Padded

/-! A masked sum fixes the retained letters and fills each other coordinate by the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {m : Fin k → ℕ} {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
variable {A : Layout F v u k} {s₀ : Fin k → Site} {Y : Fin k → Finset Site}
    {B : ∀ i, Layout F q v (Y i).card} {c₀ : Fin k → ℝ}
    {d : ℝ} {X : Finset Site} {C : Layout F q u X.card}
    {J : Type} [Fintype J]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Fin t → Fin k}

theorem vector_ones (x : J → Values n E) :
    vector (fun _ : J => 1) x = ∑ j, x j := by
  funext i
  simp only [vector,one_mul,Finset.sum_apply]
  exact sum_congr rfl fun j _ => congrFun (blend_basis (x j)) i

def mask (p : Fin t → Fin k) (n : ℕ) (z : Fin t → J) (j : Fin k) (a : J) : Jet ℂ n :=
  if ∀ i, p i = j → z i = a then 1 else 0

theorem mask_extend (hp : Function.Injective p) (z : Fin t → J)
    (x : J → Values n E) (v : Values n E) (hv : ∑ a, x a = v) :
    Function.extend p (fun i => x (z i)) (fun _ => v) =
      fun j => vector (mask p n z j) x := by
  funext j
  by_cases h : ∃ i, p i = j
  · obtain ⟨i,rfl⟩ := h
    rw [hp.extend_apply]
    have he (a : J) : mask p n z (p i) a = if z i = a then 1 else 0 := by
      simp [mask,hp.eq_iff]
    funext l
    simp only [vector,he]
    rw [sum_eq_single (z i)]
    · simp only [ite_true,one_mul]
      exact (congrFun (blend_basis (x (z i))) l).symm
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  rw [Function.extend_apply' _ _ _ h]
  have he : mask p n z j = fun _ => 1 := by
    funext a
    exact ite_eq_left fun i hi => (h ⟨i,hi⟩).elim
  rw [he,vector_ones,hv]

omit [Fintype J] in
theorem mask_prod (p : Fin t → Fin k) (n : ℕ) (z : Fin t → J) (y : Fin k → J) :
    ∏ j, mask p n z j (y j) = if z = y ∘ p then 1 else 0 := by
  split
  · rename_i he
    subst z
    exact prod_eq_one fun j _ => ite_eq_left fun i hi => congrArg y hi
  · rename_i he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ (p i)) (ite_eq_right fun h => hi (h i rfl))

theorem masked (p : Fin t → Fin k) (hp : Function.Injective p)
    (x : J → Values n E) (v : Values n E) (hv : ∑ a, x a = v)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) G)
    (T : Values n (G →L[ℝ] ℝ)) (c : (Fin t → J) → Jet ℂ n) :
    (∑ z, c z * pair T (multiply n f (Function.extend p (fun i => x (z i)) (fun _ => v)))) =
      ∑ y : Fin k → J, c (y ∘ p) * pair T (multiply n f (fun i => x (y i))) := by
  simp_rw [mask_extend hp _ x v hv,multiply_vector,pair_vector,mask_prod,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by simp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

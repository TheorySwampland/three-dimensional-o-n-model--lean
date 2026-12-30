module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Outer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Enlarge the exceptional event of the ring by the remote
bad sites. Every retained large table with negative core tests
then has small contrast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference
open Meet.Reading (project record)
open Meet (contrast)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [MeasurableSpace A] [Nonempty A]
    {p q : Letters A} {K m n r R : ℕ} {T : Word A m → ℝ} {u θ δ η t E B : ℝ}
    {O N : Set (Word A R)}

def trouble (p q : Letters A) (T : Word A m → ℝ) (θ δ : ℝ) (n : ℕ) (x : Word A R) :
    Finset Site :=
  badSet (logAt p q m x) (fun i => T (slice i m x)) θ δ (box n)

/-- Outside the exceptional ring all bad sites avoid the summation
boundary. The second exception need only have small total mass. -/
structure Screen (p q : Letters A) (T : Word A m → ℝ) (θ δ t : ℝ) (r n : ℕ)
    (O N : Set (Word A R)) : Prop where
  ring : ReadsOn (fun i : ↥(box R) => i.val ∉ box r)
    (fun x => if x ∈ O then 1 else 0)
  inner : ∀ x ∉ O, trouble p q T θ δ n x ⊆ box (r + m)
  reliable : ∀ x ∉ O, x ∉ N → Within p q m n θ x →
    Reliable (entries p (box R) x) (entries q (box R) x) (signedSum T n x) t

theorem Screen.small (h : Screen p q T θ δ t r n O N) {b : Bands K}
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hr : r + m + b.span ≤ n)
    {x : Word A R} (ho : x ∉ O) (hn : x ∉ N) (hc : clean p q T n θ δ η b x)
    (hp : 0 < entries p (box R) x) (hq : 0 < entries q (box R) x) :
    |contrast (entries p (box R) x) (entries q (box R) x)| ≤
      (K : ℝ) * η + ((box n).card : ℝ) * δ + t := by
  have hl (z : Site) (hz : z ∈ trouble p q T θ δ n x) : ‖z‖ + (b.span : ℝ) ≤ (n : ℝ) := by
    refine (add_le_add (Critical.mem_box_norm.mp (h.inner x ho hz)) le_rfl).trans ?_
    exact_mod_cast hr
  exact ((h.reliable x ho hn (Ready.ratio hc)).small hp hq).trans
    (add_le_add (Ready.bound hc hη hδ hl) le_rfl)

private theorem faultSet_ring {x z : Word A R} (hx : x ∈ faultSet p q T θ δ
    (box n \ box (r+m))) (h : project (S := box R \ box r) sdiff_subset x =
      project sdiff_subset z) : z ∈ faultSet p q T θ δ (box n \ box (r+m)) := by
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hx
  refine Set.mem_iUnion₂.mpr ⟨i,hi,?_⟩
  change slice i m x ∈ Clump.badWord p q m T θ δ at he
  rwa [slice_equal h (mem_sdiff.mp hi).2] at he

variable [Fintype A] [MeasurableSingletonClass A]

theorem Signed.screen (h : Signed p q m r n R 4 θ (signedSum T n) η E)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x) (hu : u ≤ Real.log 2)
    (hB : ∀ i ∈ box n, both p q (box R) (fault p q T θ δ i) ≤ B) :
    ∃ O N : Set (Word A R), Screen p q T θ δ (u + ((box n).card : ℝ) * δ + η) r n O N ∧
      both p q (box R) O ≤ 4 * (record p q (box R)).mass u + 5 * ((box n).card : ℝ) * B ∧
      both p q (box R) N ≤ 6 * E := by
  obtain ⟨U,N,hU,hu',hN,hr⟩ := h.outer (δ := δ) hp hq hu
  let V : Set (Word A R) := faultSet p q T θ δ (box n \ box (r+m))
  let O := U ∪ V
  refine ⟨O,N,⟨?_,?_,fun x ho => hr x fun he => ho (Or.inl he)⟩,?_,hN⟩
  · intro x z he
    have hm : project (S := box R \ box r) sdiff_subset x = project sdiff_subset z :=
      funext fun i => he ⟨i.val, sdiff_subset i.property⟩ (mem_sdiff.mp i.property).2
    have hv : x ∈ V ↔ z ∈ V := ⟨fun hx => faultSet_ring hx hm,
      fun hz => faultSet_ring hz hm.symm⟩
    have ho : x ∈ O ↔ z ∈ O := or_congr (hU x z hm) hv
    by_cases hx : x ∈ O
    · simp only [ite_eq_left hx, ite_eq_left (ho.mp hx)]
    simp only [ite_eq_right hx, ite_eq_right (mt ho.mpr hx)]
  · intro x hx i hi
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
    by_contra he
    exact hx (Or.inr (Set.mem_iUnion₂.mpr ⟨i, mem_sdiff.mpr ⟨hi₁, he⟩, hi₂⟩))
  have hs : V ⊆ faultSet p q T θ δ (box n) := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i, (mem_sdiff.mp hi).1, hx⟩
  have hw : both p q (box R) (faultSet p q T θ δ (box n)) ≤ ((box n).card : ℝ) * B := by
    refine (both_family _ _ _ _).trans ((sum_le_card_nsmul _ _ B hB).trans_eq ?_)
    rw [nsmul_eq_mul]
  refine (both_union _ _ U V).trans ?_
  linarith only [hu', hw, both_mono p q hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

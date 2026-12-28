module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Model

/-! Reindexing the outer magnetic word preserves its radial vector.
It permits the marked charge of any primary tensor family to be read
in a chart centered on the desired slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Multiple.Expansion (outerState outerState_eq)
open Stress.Visible.Spin (Family)

variable {n m : ℕ} {x : Point 2} {y : Config 2 n}

private def liftLeft (e : Equiv.Perm (Fin n)) (m : ℕ) : Equiv.Perm (Fin (n+m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin m))).trans finSumFinEquiv)

private theorem append_left {E : Type} (p : Fin n → E) (q : Fin m → E)
    (e : Equiv.Perm (Fin n)) :
    Fin.append p q ∘ liftLeft e m = Fin.append (p ∘ e) q := by
  funext a
  cases a using Fin.addCases <;> simp [liftLeft]

theorem read_outer (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) (w : Word) :
    ⟪outerState G Δ l y, vector G Δ w⟫_ℝ =
      spin G (n + w.length) (Fin.append l w.label) (Fin.append y w.point) := by
  rw [outerState_eq G Δ l hy hd, real_inner_smul_left, inner_vector hc,
    pairing, external_outer, mul_inv_cancel_left₀ ((external l hy hd).scale_pos Δ).ne']
  rfl

theorem outer_reindex (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) (e : Equiv.Perm (Fin n)) :
    outerState G Δ (l ∘ e) (y ∘ e) = outerState G Δ l y := by
  apply inner_vector_ext
  intro w
  have h := (external l hy hd).joint_distinct w
  rw [external_outer] at h
  change Function.Injective (Fin.append y w.point) at h
  rw [read_outer hc _ (hy.comp e.injective) (fun i => hd (e i)), read_outer hc _ hy hd,
    ← reindex hc (Fin.append l w.label) h (liftLeft e w.length), append_left, append_left]

theorem active_recentered (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (T : Family (Primary G Δ 3)) : Recentered (Mirror.active G Δ (Mirror.values T)) := by
  intro r z w l i hx A
  obtain ⟨q, hq, hd⟩ := Mirror.has_scale hx
  let e := Equiv.swap 0 i
  let p := (Fin.cons 0 (recenter i w) : Config 2 (r+1))
  let Y := magnify q (w i + z,w)
  have he : magnify q (z,p) = Y ∘ e := by
    unfold p
    rw [← recenter_eq]
    funext a
    simp only [Y, e, magnify, Function.comp_apply]
    congr 1
    abel
  have hy : Function.Injective Y :=
    magnify_injective (p := (w i + z,w)) hq (Fin.cons_injective_iff.mp hx).2
  have hd' : ∀ j, 1 < radius (magnify q (z,p) j) := by
    rw [he]
    exact fun j => hd (e j)
  have hv : Mirror.polarize (Mirror.values T) A ∈ Primary G Δ 3 :=
    Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (T a b).property
  rw [singleStress, singleStress, Mirror.active_cons, Mirror.active_cons,
    Mirror.evaluate_eq hc hb hv.1 l hx hq hd,
    Mirror.evaluate_eq hc hb hv.1 _ (RadialBridge.distinct_center hx) hq hd',
    Multiple.Expansion.measure, Multiple.Expansion.measure]
  have ht := outer_reindex hc l hy hd e
  rw [← he] at ht
  unfold e at ht
  rw [permute_mark] at ht
  rw [ht]

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

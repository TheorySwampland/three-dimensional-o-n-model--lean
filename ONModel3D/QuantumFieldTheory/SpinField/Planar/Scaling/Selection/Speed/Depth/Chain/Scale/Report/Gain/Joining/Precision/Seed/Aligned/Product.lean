module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Chosen

/-! The same ordered product handles both the unselected letters
and the marked columns, including the empty support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow
open Acceleration
open Acceleration.Support (Space displace)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X X' Y Y' : Finset Site} {z : Site}
    {θ : Wide} {l : ℕ} {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Start (Source layout)

variable (S : Source F u r θ V) (U : Site → A → Space F (r/2) r {0})

theorem background_slide {c : ↥X → A} {c' : ↥X' → A} (e : Register.shift z X = X')
    (p : Fin l ≃ ↥X) (q : Fin l ≃ ↥X') (hp : ∀ i, (q i).val = z + (p i).val)
    (hu : ∀ x a, U (z+x) a = U x a)
    (hc : ∀ i : ↥X, ∀ j : ↥X', j.val = z+i.val → c' j = c i) :
    background S U q c' = displace e (background S U p c) := by
  let L := layout F S.pos le_rfl p
  let R := layout F S.pos le_rfl q
  have ha : Support.Layout.Aligned L R (fun _ => 0) z := by
    refine ⟨e, fun _ => Support.shift_zero {0}, fun _ => rfl, fun i => ?_⟩
    change (1:ℝ) • (r • embed (0:Site)) + r • embed (q i).val = _
    rw [hp, map_zero, smul_zero, smul_zero, zero_add, map_add, smul_add, add_comm]
    rfl
  have hs : (fun i => U (q i).val (c' (q i))) =
      (fun i => displace (ha.source i) (U (p i).val (c (p i)))) := by
    funext i
    rw [hc _ _ (hp i), hp i, hu]
    exact (Support.displace_zero _).symm
  rw [background, background, hs]
  exact Support.Layout.product_slide L R _ ha _ _ _ _

theorem rest_slide {c : ↥X → A} {c' : ↥X' → A} (e : Register.shift z X = X')
    (hu : ∀ x a, U (z+x) a = U x a)
    (hc : ∀ i : ↥X, ∀ j : ↥X', j.val = z+i.val → c' j = c i) :
    background S U (rest X') c' = displace e (background S U (rest X) c) := by
  have aux (n : ℕ) (h : X.card = n) :
      background S U (rest X) c = background S U (Register.sorted X n h) c := by
    subst n
    rfl
  have hx := Start.shift_size e
  rw [aux _ hx]
  exact background_slide S U e _ _ (Register.sorted_shift hx rfl e) hu hc

variable (J : Site → A → V →L[ℝ] Space F (r/2) r {0}) (v : V)

theorem choice_product_eq (c : ↥Y → A) (p : Fin l ≃ ↥Y) :
    (choice S J c).product p (fun _ => v) = background S (fun x a => J x a v) p c := by
  change (layout F S.pos le_rfl p).product θ S.protect S.small
      (fun i => (choice S J c).column (p i).val v) = _
  simp only [choice_on]
  rfl

theorem choice_singleton (x : Site) (c : ↥({x} : Finset Site) → A) :
    (choice S J c).chosen {x} 1 (Finset.card_singleton x) (fun _ => v) =
      Start.move F (r/2) r x (J x (c ⟨x, Finset.mem_singleton_self x⟩) v) := by
  rw [← Source.seed_exact, Source.seed_singleton, Source.place,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [Start.include_refl, choice_on S J c ⟨x, Finset.mem_singleton_self x⟩]

theorem choice_slide {c : ↥Y → A} {c' : ↥Y' → A} (f : Register.shift z Y = Y')
    (h : Y.card = l) (h' : Y'.card = l) (hv : ∀ x a, J (z+x) a v = J x a v)
    (hc : ∀ i : ↥Y, ∀ j : ↥Y', j.val = z+i.val → c' j = c i) :
    (choice S J c').chosen Y' l h' (fun _ => v) =
      displace f ((choice S J c).chosen Y l h (fun _ => v)) := by
  have product {m : ℕ} (p : Fin m ≃ ↥Y) (q : Fin m ≃ ↥Y')
      (hp : ∀ i, (q i).val = z + (p i).val) :
      (choice S J c').product q (fun _ => v) =
        displace f ((choice S J c).product p (fun _ => v)) := by
    rw [choice_product_eq, choice_product_eq]
    exact background_slide S (fun x a => J x a v) f p q hp hv hc
  cases l with
  | zero =>
    exact product (Finset.equivFinOfCardEq h).symm (Finset.equivFinOfCardEq h').symm
      (fun i => Fin.elim0 i)
  | succ l =>
    cases l with
    | zero =>
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
      have he : {z+x} = Y' := (Support.shift_one z x).symm.trans f
      subst he
      rw [choice_singleton, choice_singleton, Bundle.displace_move,
        hc ⟨x, Finset.mem_singleton_self x⟩ ⟨z+x, Finset.mem_singleton_self _⟩ rfl, hv]
    | succ l =>
      exact product _ _ (Register.sorted_shift h h' f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end

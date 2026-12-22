module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark.Tuple

/-! A single marked functional at fixed common bond multiplicities.
It retains exactly the same-sign connection in the difference layer.
The sum layer has not yet been evaluated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark

open Trail Bridge Bridge.Orientation
open Bridge.Loop (incidence)

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "B" => List (I × I)

def endpoints (loc : I ↪ Site) (a b c d : I) : Fin 4 → Site :=
  ![loc a,loc b,loc c,loc d]

def eligible (l : ℕ) {m : ℕ} (t : Fin m → Site) (e : Fin 4 → Site) : Prop :=
  Pairwise (fun i j => (l:ℝ) ≤ dist (t i) (t j)) ∧
    ∀ i j, (radius l : ℝ) ≤ dist (t i) (e j)

def functional (loc : I ↪ Site) (a b c d : I) (k : B) : (Sample → ℝ) →ₗ[ℝ] ℝ where
  toFun F := pair k a b c d (observe loc (endpoints loc a b c d) (incidence k [a,b,c,d]) F)
  map_add' F G := by
    change pair _ _ _ _ _ _ = _ + _
    rw [← pair_add]
    exact pair_congr fun t u _ _ _ _ => average_add _ t u
      (fun q => F (report loc _ t u q)) (fun q => G (report loc _ t u q))
  map_smul' z F := by
    rw [RingHom.id_apply,smul_eq_mul,← pair_mul]
    exact pair_congr fun t u _ _ _ _ => average_mul _ t u z (fun q => F (report loc _ t u q))

variable (loc : I ↪ Site) (a b c d : I) (k : List (I × I))

theorem functional_mono : Monotone (functional loc a b c d k) :=
  fun _ _ h => pair_mono fun _ _ _ _ ht hu =>
    observe_mono loc _ (capacity ht hu) h

theorem functional_total : functional loc a b c d k 1 =
    (orient k (four a d b c) + orient k (four a b c d) - orient k (four a c b d)) / 2 := by
  rw [← pair_total]
  exact pair_congr fun t u _ _ _ _ => average_one _ t u

theorem functional_visit (x : I) :
    orient k (collect a b c d x) ≤ 12 * functional loc a b c d k (visit (loc x)) ∧
    functional loc a b c d k (visit (loc x)) ≤ orient k (collect a b c d x) / 2 := by
  have he : functional loc a b c d k (visit (loc x)) =
      pair k a b c d (fun t u =>
        chance (incidence k [a,b,c,d] x) * ((t.count x : ℝ)*u.count x)) :=
    pair_congr fun t u _ _ _ _ => observe_visit loc _ _ x t u
  rw [he]
  exact mark_point k a b c d x

theorem ineligible {m l : ℕ} {X : Fin m → Site}
    (h : ¬ eligible l X (endpoints loc a b c d)) :
    functional loc a b c d k (chain l X) = 0 := by
  rw [← pair_zero k a b c d]
  apply pair_congr
  intro t u r w _ _
  unfold observe average
  apply Finset.sum_eq_zero
  intro q _
  have hc : chain l X (report loc (endpoints loc a b c d) t u q) = 0 := by
    rw [chain]
    split
    · rename_i ht
      exact (h ⟨ht.2.1,ht.2.2.1⟩).elim
    · rfl
  simp only [hc,mul_zero]

theorem functional_chain {m : ℕ} (l : ℕ) {X : Fin m → I} (hm : Odd m)
    (hx : Function.Injective X) :
    functional loc a b c d k (chain l (loc ∘ X)) ≤
      (2 * 12^m) * orient k (turned a b c d (List.ofFn X)) := by
  have hn := List.nodup_ofFn.mpr hx
  have ho : Odd (List.ofFn X).length := by rwa [List.length_ofFn]
  have h₁ := pair_ordered k a b c d hn ho
  have h₂ := pair_backward k a b c d hn ho
  rw [List.length_ofFn] at h₁ h₂
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [← pair_add]
  apply pair_mono
  intro t u r w ht hu
  simpa only [marks,List.map_ofFn,List.prod_ofFn,Function.comp_apply] using
    observe_chain loc (endpoints loc a b c d) (capacity ht hu) l hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark
end

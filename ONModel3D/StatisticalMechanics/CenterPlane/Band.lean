module

public import ONModel3D.StatisticalMechanics.CenterPlane.OrbitRecovery
public import ONModel3D.StatisticalMechanics.CenterPlane.Front

/-! Recovering the upper neighbours of a set of plane sites in
center-plane/diamond.md, lines 22–36. At each induction step the
unrecovered sites may still carry an arbitrary product of normal weights. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory

def upper (k : Fin 3) (I : Set Site) : Set Site :=
  (fun x : Site => x + Pi.single k 1) '' I

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {I : Set Site}
    {μ ν : Measure (SpinConfiguration N)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem front_insert_update {x : Site} {D : Finset Site} (hx : x ∉ D)
    (g : Site → Rot N) (u : Rot N) :
    front β k (insert x D) (Function.update g x u) =
      normalWeight β k x u * front β k D g := by
  rw [front_insert β k hx, Function.update_self]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun y hy => ?_)
  rw [Function.update_of_ne (show y ≠ x from fun h => hx (h ▸ hy))]

theorem agreesOn_upper_fin (hβ : 0 < β) (hI : I ⊆ plane k)
    (h : ∀ D : Finset Site, (D : Set Site) ⊆ I → ∀ g : Site → Rot N,
      AgreesOn (reweight μ (front β k D g)) (reweight ν (front β k D g)) (plane k))
    (A : Finset Site) (hA : (A : Set Site) ⊆ I)
    (D : Finset Site) (hD : (D : Set Site) ⊆ I) (hd : Disjoint A D) (g : Site → Rot N) :
    AgreesOn (reweight μ (front β k D g)) (reweight ν (front β k D g))
      (upper k (A : Set Site) ∪ plane k) := by
  induction A using Finset.induction_on generalizing D g with
  | empty => simpa [upper] using h D hD g
  | @insert x A hx ih =>
    obtain ⟨hxD, hd'⟩ := Finset.disjoint_insert_left.mp hd
    have hxi := hA (Finset.mem_insert_self x A)
    have hi : (↑(insert x D : Finset Site) : Set Site) ⊆ I := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hxi hD
    rw [Finset.coe_insert, upper, Set.image_insert_eq, Set.insert_union]
    refine agreesOn_insert_of_normal hβ (Set.mem_union_right _ (hI hxi)) ?_
    intro F hF u
    have he := ih (fun _ hz => hA (Finset.mem_insert_of_mem hz)) (insert x D) hi
      (Finset.disjoint_insert_right.mpr ⟨hx, hd'⟩) (Function.update g x u) F hF
    rw [integral_reweight (fun σ => (front_pos β k _ _ σ).le),
      integral_reweight (fun σ => (front_pos β k _ _ σ).le)] at he ⊢
    simpa only [front_insert_update hxD, ContinuousMap.mul_apply, mul_assoc] using he

theorem agreesOn_upper (hβ : 0 < β) (hI : I ⊆ plane k)
    (h : ∀ D : Finset Site, (D : Set Site) ⊆ I → ∀ g : Site → Rot N,
      AgreesOn (reweight μ (front β k D g)) (reweight ν (front β k D g)) (plane k)) :
    AgreesOn μ ν (upper k I ∪ plane k) := by
  classical
  let A (n : ℕ) := (box n).filter (· ∈ I)
  have ha (n : ℕ) : (A n : Set Site) ⊆ I := fun _ hx => (Finset.mem_filter.mp hx).2
  have he (n : ℕ) : AgreesOn μ ν (upper k (A n : Set Site) ∪ plane k) := by
    intro F hF
    have ht := agreesOn_upper_fin hβ hI h (A n) (ha n) ∅ (by simp) (by simp)
      (fun _ => LinearIsometryEquiv.refl ℝ _) F hF
    rw [integral_reweight (fun σ => (front_pos β k _ _ σ).le),
      integral_reweight (fun σ => (front_pos β k _ _ σ).le)] at ht
    simpa only [front_apply, Finset.prod_empty, mul_one] using ht
  apply agreesOn_of_exhaustion (l := atTop) he
  rintro _ (⟨x, hx, rfl⟩ | hx)
  · filter_upwards [eventually_subset_box {x}] with n hn
    exact .inl ⟨x, Finset.mem_filter.mpr ⟨hn (Finset.mem_singleton_self x), hx⟩, rfl⟩
  · exact Eventually.of_forall fun _ => .inr hx

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

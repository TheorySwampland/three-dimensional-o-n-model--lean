module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Local.Definition

/-! The mass of close pairs is symmetric in two independent samples
and decreases with the cutoff. For two separated regions, a common
small cutoff makes every crossing term zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)

variable {n : ℕ} {δ ρ ε : ℝ} {w v : Dose} {A B : Set (Point 2)}

theorem near_symm (n : ℕ) (δ : ℝ) (w v : Dose) : near n δ w v = near n δ v w := by
  simp only [near, sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [dist_comm, mul_left_comm]

theorem near_mono (hw : 0 ≤ w) (hv : 0 ≤ v) (hδ : δ ≤ ρ) :
    near n δ w v ≤ near n ρ w v := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hv j)) (hw i)
  dsimp only
  by_cases h : ρ ≤ dist (point n i) (point n j)
  · rw [ite_eq_left (hδ.trans h), ite_eq_left h]
  rw [ite_eq_right h]
  split <;> norm_num

theorem near_zero_of_apart (hab : Apart ρ A B)
    (hw : ∀ i ∈ w.support, point n i ∈ A) (hv : ∀ j ∈ v.support, point n j ∈ B)
    (hδ : δ ≤ ρ) : near n δ w v = 0 := by
  refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun j hj => mul_eq_zero_of_right _ ?_
  exact ite_eq_left (hδ.trans (hab _ (hw i hi) _ (hv j hj)))

theorem Apart.symm (h : Apart ρ A B) : Apart ρ B A := by
  intro x hx y hy
  rw [dist_comm]
  exact h y hy x hx

variable {P N : List Dose} {p : List Site}

theorem Supported.spots (hP : Supported n P A) (hp : Picks P p) :
    Spots (p.map (point n)) A := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨w, hw, hiw⟩ := hp.mem hi
  exact hP w hw i hiw

theorem Supported.mono (hP : Supported n P A) (hAB : A ⊆ B) : Supported n P B :=
  fun w hw i hi => hAB (hP w hw i hi)

theorem Supported.append (hP : Supported n P A) (hN : Supported n N B) :
    Supported n (P ++ N) (A ∪ B) := by
  intro w hw i hi
  rcases List.mem_append.mp hw with hw | hw
  · exact .inl (hP w hw i hi)
  · exact .inr (hN w hw i hi)

theorem Supported.perm (hP : Supported n P A) (hp : P.Perm N) : Supported n N A :=
  fun w hw => hP w (hp.mem_iff.mpr hw)

private theorem shrink (hP : Probability P) (hδ : δ ≤ ρ)
    (hp : P.Pairwise (fun w v => near n ρ w v ≤ ε)) :
    P.Pairwise (fun w v => near n δ w v ≤ ε) :=
  hp.imp_of_mem fun hw hv h => (near_mono (hP.pos _ hw) (hP.pos _ hv) hδ).trans h

variable {α β : Type*} {L : Filter α} {L' : Filter β} {n : α → ℕ}
    {P N : α → List Dose} {k l : ℕ}

theorem Local.mono (h : Local L n P k A) (hAB : A ⊆ B) : Local L n P k B where
  length := h.length
  prob := h.prob
  supported := h.supported.mono fun _ hp => hp.mono hAB
  scattered := h.scattered

theorem Local.comp (h : Local L n P k A) {u : β → α} (ht : Tendsto u L' L) :
    Local L' (n ∘ u) (P ∘ u) k A where
  length := ht.eventually h.length
  prob := ht.eventually h.prob
  supported := ht.eventually h.supported
  scattered ε he := by
    obtain ⟨δ, hδ, hd⟩ := h.scattered ε he
    exact ⟨δ, hδ, ht.eventually hd⟩

theorem Local.perm (hP : Local L n P k A) (hp : ∀ᶠ a in L, (P a).Perm (N a)) :
    Local L n N k A where
  length := by
    filter_upwards [hP.length, hp] with a ha h
    exact h.length_eq.symm.trans ha
  prob := by
    filter_upwards [hP.prob, hp] with a ha h w hw
    exact ha w (h.mem_iff.mpr hw)
  supported := by
    filter_upwards [hP.supported, hp] with a ha h
    exact ha.perm h
  scattered ε he := by
    obtain ⟨δ, hδ, hd⟩ := hP.scattered ε he
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hd, hp] with a ha h
    exact ha.perm h fun {x y} hxy => (near_symm (n a) δ y x).trans_le hxy

theorem Local.sublist (hP : Local L n P k A) (hs : ∀ᶠ a in L, (N a).Sublist (P a))
    (hl : ∀ᶠ a in L, (N a).length = l) : Local L n N l A where
  length := hl
  prob := by
    filter_upwards [hP.prob, hs] with a ha h w hw
    exact ha w (h.subset hw)
  supported := by
    filter_upwards [hP.supported, hs] with a ha h w hw
    exact ha w (h.subset hw)
  scattered ε he := by
    obtain ⟨δ, hδ, hd⟩ := hP.scattered ε he
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hd, hs] with a ha h
    exact ha.sublist h

theorem Local.append (hP : Local L n P k A) (hN : Local L n N l B)
    (hρ : 0 < ρ) (hab : Apart ρ A B) :
    Local L n (fun a => P a ++ N a) (k + l) (A ∪ B) where
  length := by
    filter_upwards [hP.length, hN.length] with a hp hn
    rw [List.length_append, hp, hn]
  prob := by
    filter_upwards [hP.prob, hN.prob] with a hp hn
    exact hp.append hn
  supported := by
    filter_upwards [hP.supported, hN.supported] with a hp hn
    exact hp.append hn
  scattered ε he := by
    obtain ⟨s, hs, hp⟩ := hP.scattered ε he
    obtain ⟨t, ht, hn⟩ := hN.scattered ε he
    refine ⟨min ρ (min s t), lt_min hρ (lt_min hs ht), ?_⟩
    filter_upwards [hp, hn, hP.prob, hN.prob, hP.supported, hN.supported]
      with a hp' hn' h₁ h₂ h₃ h₄
    refine List.pairwise_append.mpr ⟨shrink h₁ ((min_le_right _ _).trans (min_le_left _ _)) hp',
      shrink h₂ ((min_le_right _ _).trans (min_le_right _ _)) hn', ?_⟩
    intro w hw v hv
    exact (near_zero_of_apart hab (h₃ w hw) (h₄ v hv) (min_le_left _ _)).trans_le he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

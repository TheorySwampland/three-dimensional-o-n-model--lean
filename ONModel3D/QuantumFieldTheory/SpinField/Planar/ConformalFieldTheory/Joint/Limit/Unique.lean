module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Legs

/-!
# The magnetic words determine the joint kernel

Any conserved field can be moved to the first slot and replaced by
magnetic pairs. This leaves one conserved field less. Two kernels with
the same magnetic words which both allow these splittings are therefore
equal at distinct points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {G H : Mixed} {K : Critical.Interaction.Kernel 2} {Δ Bj Bt : ℝ} {n : ℕ}

/-- The pointwise content of the two splittings, with the algebra of the
polarizations and the given magnetic words. -/
structure Resolved (K : Critical.Interaction.Kernel 2) (Δ Bj Bt : ℝ) (G : Mixed) : Prop where
  magnetic : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    G n (spin ∘ l) x = K n l x
  permutation : ∀ n l (x : Config 2 n), Function.Injective x →
    ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x
  spinLinear : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun v : Current.SpinVector => G n (Function.update l i (.inl (.inl v))) x)
  currentLinear : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun v : Point 2 => G n (Function.update l i (axial v)) x)
  tensorLinear : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun A : Frame 2 => G n (Function.update l i (.inr A)) x)
  transpose : ∀ n l (x : Config 2 n), Function.Injective x → ∀ (i : Fin n) (A : Frame 2),
    G n (Function.update l i (.inr A.transpose)) x = G n (Function.update l i (.inr A)) x
  pair : ∀ n (l : Fin n → Label) (v : Point 2), radius v = 1 →
    ∀ x : Config 2 (n + 1), Function.Injective x →
      Tendsto (fun h => splitPair G Δ Bj h v l x) (𝓝[>] 0)
        (𝓝 (G (n + 1) (Fin.cons (axial v) l) x))
  quad : ∀ n (l : Fin n → Label) (T : Stress.Tensor), T.IsSymm →
    ∀ x : Config 2 (n + 1), Function.Injective x →
      Tendsto (fun h => splitTensor G Δ Bt h T l x) (𝓝[>] 0)
        (𝓝 (G (n + 1) (Fin.cons (.inr T) l) x))

/-- The number of conserved fields in a word. -/
def conserved (l : Fin n → Label) : ℕ :=
  ∑ j, match l j with
    | .inl (.inl _) => 0
    | _ => 1

theorem conserved_spin (c d : Fin 2) (l : Fin n → Label) :
    conserved (Fin.cons (spin c) (Fin.cons (spin d) l) : Fin (n + 2) → Label) = conserved l := by
  simp only [conserved, Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n), Fin.cons_zero,
    Fin.cons_succ, spin, Current.spin, zero_add]

/-- Words of polarized spins follow from the two basic components. -/
theorem Resolved.spins (hG : Resolved K Δ Bj Bt G) (hH : Resolved K Δ Bj Bt H) {x : Config 2 n}
    (hx : Function.Injective x) (v : Fin n → Current.SpinVector) :
    G n (fun i => .inl (.inl (v i))) x = H n (fun i => .inl (.inl (v i))) x := by
  classical
  have key : ∀ s : Finset (Fin n), ∀ v : Fin n → Current.SpinVector,
      (∀ j, j ∉ s → ∃ c : Fin 2, v j = Pi.single c 1) →
        G n (fun i => .inl (.inl (v i))) x = H n (fun i => .inl (.inl (v i))) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v hv
      choose c hc using fun j => hv j (Finset.notMem_empty j)
      have he : (fun i => .inl (.inl (v i)) : Fin n → Label) = spin ∘ c := by
        funext i
        rw [hc i]
        rfl
      rw [he, hG.magnetic n c x hx, hH.magnetic n c x hx]
    | insert i s hi ih =>
      intro v hv
      let l : Fin n → Label := fun i => .inl (.inl (v i))
      have hu (w : Current.SpinVector) : Function.update l i (.inl (.inl w)) =
          fun j => .inl (.inl (Function.update v i w j)) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self]
        · simp only [Function.update_of_ne hj, l]
      have hb (c : Fin 2) : G n (Function.update l i (.inl (.inl (Pi.single c 1)))) x =
          H n (Function.update l i (.inl (.inl (Pi.single c 1)))) x := by
        rw [hu]
        refine ih _ fun j hj => ?_
        rcases eq_or_ne j i with rfl | hji
        · exact ⟨c, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne hji]
          exact hv j fun hm => (Finset.mem_insert.mp hm).elim hji hj
      have hf := hG.spinLinear n l x hx i
      have hg := hH.spinLinear n l x hx i
      have hfg : hf.mk' _ = hg.mk' _ := LinearMap.pi_ext' fun c => LinearMap.ext_ring (hb c)
      have h := congrArg (fun T : Current.SpinVector →ₗ[ℝ] ℝ => T (v i)) hfg
      have hs : Function.update l i (.inl (.inl (v i))) = l := Function.update_eq_self i l
      simpa only [IsLinearMap.mk'_apply, hs] using h
  exact key Finset.univ v fun j hj => (hj (Finset.mem_univ j)).elim

theorem splitPair_congr {l : Fin n → Label} {h : ℝ} {v : Point 2} {x : Config 2 (n + 1)}
    (he : ∀ c d : Fin 2, G (n + 2) (Fin.cons (spin c) (Fin.cons (spin d) l)) (ends (-(h • v)) x) =
      H (n + 2) (Fin.cons (spin c) (Fin.cons (spin d) l)) (ends (-(h • v)) x)) :
    splitPair G Δ Bj h v l x = splitPair H Δ Bj h v l x := by
  simp only [ends, sub_neg_eq_add, ← sub_eq_add_neg] at he
  simp only [splitPair, he]

theorem splitTensor_congr {l : Fin n → Label} {h : ℝ} {T : Stress.Tensor} {x : Config 2 (n + 1)}
    (he : ∀ k s (c : Fin 2), G (n + 2) (Fin.cons (spin c) (Fin.cons (spin c) l))
        (ends (h • Stress.faceDirection k s) x) =
      H (n + 2) (Fin.cons (spin c) (Fin.cons (spin c) l))
        (ends (h • Stress.faceDirection k s) x)) :
    splitTensor G Δ Bt h T l x = splitTensor H Δ Bt h T l x := by
  simp only [ends] at he
  simp only [splitTensor, he]

theorem arm_eventually {x : Config 2 (n + 1)} (hx : Function.Injective x) {v : Point 2}
    (hv : v ≠ 0) : ∀ᶠ h in 𝓝[>] (0 : ℝ), Function.Injective (ends (h • v) x) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hh.smul_const v
  rw [zero_smul] at ht
  refine ends_eventually hx tendsto_const_nhds ht ?_
  filter_upwards [self_mem_nhdsWithin] with h hp
  exact smul_ne_zero (ne_of_gt hp) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end

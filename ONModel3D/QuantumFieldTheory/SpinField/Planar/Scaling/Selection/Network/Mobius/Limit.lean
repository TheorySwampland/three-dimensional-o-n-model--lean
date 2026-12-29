module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Monic

/-! Convergent families of tables. Points and coefficients converge and the
limiting points of each product are separate. Such families are closed
under the algebraic operations, and their correlations converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation MvPolynomial Filter
open Critical.Interaction (Kernel)
open scoped Topology

namespace Table

variable {I : Type*} {l : Filter I} {K : I → Kernel 2} {K₀ : Kernel 2}
    {S T : I → Table} {S₀ T₀ : Table} {U V : Set (Point 2)} {n m : ℕ}

/-- A finite family of products whose points and coefficients converge
while the points of each product stay separate in the limit. -/
def Converges (l : Filter I) (T : I → Table) (T₀ : Table) (V : Set (Point 2)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (i : ∀ j, Fin (n j) → Fin 2)
    (c : I → J → ℝ) (c₀ : J → ℝ) (x : I → ∀ j, Config 2 (n j)) (x₀ : ∀ j, Config 2 (n j)),
    (∀ a, T a = ∑ j, c a j • monic (i j) (x a j)) ∧
    T₀ = ∑ j, c₀ j • monic (i j) (x₀ j) ∧
    (∀ j, Tendsto (fun a => c a j) l (𝓝 (c₀ j))) ∧
    (∀ j, Tendsto (fun a => x a j) l (𝓝 (x₀ j))) ∧
    (∀ j, Function.Injective (x₀ j)) ∧ ∀ j k, x₀ j k ∈ V

/-- The kernels converge at separate points, also when the points move. -/
def Kernels (l : Filter I) (K : I → Kernel 2) (K₀ : Kernel 2) : Prop :=
  ∀ (n : ℕ) (i : Fin n → Fin 2) (x : I → Config 2 n) (x₀ : Config 2 n),
    Function.Injective x₀ → Tendsto x l (𝓝 x₀) →
      Tendsto (fun a => K a n i (x a)) l (𝓝 (K₀ n i x₀))

theorem eventually_injective {x : I → Config 2 n} {x₀ : Config 2 n}
    (hx : Function.Injective x₀) (h : Tendsto x l (𝓝 x₀)) :
    ∀ᶠ a in l, Function.Injective (x a) := by
  have hp (i j : Fin n) : ∀ᶠ a in l, i ≠ j → x a i ≠ x a j := by
    by_cases hij : i = j
    · exact .of_forall fun _ hn => (hn hij).elim
    have hn : x₀ i ≠ x₀ j := fun he => hij (hx he)
    exact (((tendsto_pi_nhds.mp h i).prodMk_nhds (tendsto_pi_nhds.mp h j)).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hn)).mono fun _ h _ => h
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => hp i j] with a ha i j he
  by_contra hij
  exact ha i j hij he

theorem Converges.value (h : Converges l T T₀ V) (hK : Kernels l K K₀)
    (hs : ∀ a, Symmetric (K a)) (hs₀ : Symmetric K₀) :
    Tendsto (fun a => Table.value (K a) (T a)) l (𝓝 (Table.value K₀ T₀)) := by
  obtain ⟨J,_,n,i,c,c₀,x,x₀,hT,hT₀,hc,hx,hi,_⟩ := h
  have ht := tendsto_finsetSum (Finset.univ : Finset J) fun j _ =>
    (hc j).mul (hK (n j) (i j) (fun a => x a j) (x₀ j) (hi j) (hx j))
  have he : Table.value K₀ T₀ = ∑ j, c₀ j * K₀ (n j) (i j) (x₀ j) := by
    rw [hT₀,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,value_monic hs₀ _ (hi j),smul_eq_mul]
  rw [he]
  refine ht.congr' ?_
  filter_upwards [eventually_all.mpr fun j => eventually_injective (hi j) (hx j)] with a ha
  rw [hT a,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,value_monic (hs a) _ (ha j),smul_eq_mul]

theorem Converges.clean (h : Converges l T T₀ V) : T₀ ∈ Clean V := by
  obtain ⟨J,_,n,i,c,c₀,x,x₀,_,hT₀,_,_,hi,hV⟩ := h
  rw [hT₀]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (clean_monic _ (hi j) (hV j))

/-- The members of the family are clean on every open set around the limit. -/
theorem Converges.eventually (h : Converges l T T₀ V) (hV : V ⊆ U) (hU : IsOpen U) :
    ∀ᶠ a in l, T a ∈ Clean U := by
  obtain ⟨J,_,n,i,c,c₀,x,x₀,hT,_,_,hx,hi,hV'⟩ := h
  filter_upwards [eventually_all.mpr fun j => eventually_injective (hi j) (hx j),
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      (tendsto_pi_nhds.mp (hx j) k).eventually (hU.mem_nhds (hV (hV' j k)))] with a ha hb
  rw [hT a]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (clean_monic _ (ha j) (hb j))

theorem Converges.mono (h : Converges l T T₀ U) (hU : U ⊆ V) : Converges l T T₀ V := by
  obtain ⟨J,hJ,n,i,c,c₀,x,x₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨J,hJ,n,i,c,c₀,x,x₀,h₁,h₂,h₃,h₄,h₅,fun j k => hU (h₆ j k)⟩

theorem Converges.add (hS : Converges l S S₀ V) (hT : Converges l T T₀ V) :
    Converges l (fun a => S a + T a) (S₀ + T₀) V := by
  obtain ⟨J,_,n,i,c,c₀,x,x₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hS
  obtain ⟨J',_,n',i',c',c₀',x',x₀',h₁',h₂',h₃',h₄',h₅',h₆'⟩ := hT
  refine ⟨J ⊕ J',inferInstance,Sum.elim n n',Sum.rec i i',fun a => Sum.elim (c a) (c' a),
    Sum.elim c₀ c₀',fun a => Sum.rec (x a) (x' a),Sum.rec x₀ x₀',fun a => ?_,?_,?_,?_,?_,?_⟩
  · change S a + T a = _
    rw [h₁ a,h₁' a,Fintype.sum_sum_type]
    rfl
  · rw [h₂,h₂',Fintype.sum_sum_type]
    rfl
  · rintro (j | j)
    exacts [h₃ j,h₃' j]
  · rintro (j | j)
    exacts [h₄ j,h₄' j]
  · rintro (j | j)
    exacts [h₅ j,h₅' j]
  · rintro (j | j)
    exacts [h₆ j,h₆' j]

theorem Converges.smul (hT : Converges l T T₀ V) {b : I → ℝ} {b₀ : ℝ}
    (hb : Tendsto b l (𝓝 b₀)) : Converges l (fun a => b a • T a) (b₀ • T₀) V := by
  obtain ⟨J,hJ,n,i,c,c₀,x,x₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hT
  refine ⟨J,hJ,n,i,fun a j => b a * c a j,fun j => b₀ * c₀ j,x,x₀,fun a => ?_,?_,
    fun j => hb.mul (h₃ j),h₄,h₅,h₆⟩
  · change b a • T a = _
    rw [h₁ a,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
  · rw [h₂,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _

theorem Converges.mul (hS : Converges l S S₀ U) (hT : Converges l T T₀ V) (hd : Disjoint U V) :
    Converges l (fun a => S a * T a) (S₀ * T₀) (U ∪ V) := by
  obtain ⟨J,_,n,i,c,c₀,x,x₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hS
  obtain ⟨J',_,n',i',c',c₀',x',x₀',h₁',h₂',h₃',h₄',h₅',h₆'⟩ := hT
  have he (c : J → ℝ) (c' : J' → ℝ) (x : ∀ j, Config 2 (n j)) (x' : ∀ j, Config 2 (n' j)) :
      (∑ j, c j • monic (i j) (x j)) * ∑ j, c' j • monic (i' j) (x' j) =
        ∑ j : J × J', (c j.1 * c' j.2) • monic (Fin.append (i j.1) (i' j.2))
          (Fin.append (x j.1) (x' j.2)) := by
    rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [monic_append,smul_mul_smul_comm]
  refine ⟨J × J',inferInstance,fun j => n j.1 + n' j.2,fun j => Fin.append (i j.1) (i' j.2),
    fun a j => c a j.1 * c' a j.2,fun j => c₀ j.1 * c₀' j.2,
    fun a j => Fin.append (x a j.1) (x' a j.2),fun j => Fin.append (x₀ j.1) (x₀' j.2),
    fun a => ?_,?_,fun j => (h₃ j.1).mul (h₃' j.2),fun j => ?_,fun j => ?_,fun j k => ?_⟩
  · change S a * T a = _
    rw [h₁ a,h₁' a]
    exact he _ _ _ _
  · rw [h₂,h₂']
    exact he _ _ _ _
  · refine tendsto_pi_nhds.mpr fun k => ?_
    cases k using Fin.addCases with
    | left k => simpa only [Fin.append_left] using tendsto_pi_nhds.mp (h₄ j.1) k
    | right k => simpa only [Fin.append_right] using tendsto_pi_nhds.mp (h₄' j.2) k
  · refine Fin.append_injective_iff.mpr ⟨h₅ j.1,h₅' j.2,fun a b h => ?_⟩
    exact Set.disjoint_left.mp hd (h₆ j.1 a) (h ▸ h₆' j.2 b)
  · cases k using Fin.addCases with
    | left k =>
      change Fin.append (x₀ j.1) (x₀' j.2) _ ∈ U ∪ V
      rw [Fin.append_left]
      exact Or.inl (h₆ j.1 k)
    | right k =>
      change Fin.append (x₀ j.1) (x₀' j.2) _ ∈ U ∪ V
      rw [Fin.append_right]
      exact Or.inr (h₆' j.2 k)

/-- Weighted maps which converge near the limiting points. -/
theorem Converges.push (hT : Converges l T T₀ V) {f : I → Point 2 → Point 2}
    {f₀ : Point 2 → Point 2} {u : I → Point 2 → ℝ} {u₀ : Point 2 → ℝ}
    (hf : ∀ x₀ ∈ V, ∀ x : I → Point 2, Tendsto x l (𝓝 x₀) →
      Tendsto (fun a => f a (x a)) l (𝓝 (f₀ x₀)) ∧ Tendsto (fun a => u a (x a)) l (𝓝 (u₀ x₀)))
    (hi : Set.InjOn f₀ V) :
    Converges l (fun a => Table.push (f a) (u a) (T a)) (Table.push f₀ u₀ T₀) (f₀ '' V) := by
  obtain ⟨J,hJ,n,i,c,c₀,x,x₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hT
  refine ⟨J,hJ,n,i,fun a j => c a j * ∏ k, u a (x a j k),fun j => c₀ j * ∏ k, u₀ (x₀ j k),
    fun a j => f a ∘ x a j,fun j => f₀ ∘ x₀ j,fun a => ?_,?_,fun j => ?_,fun j => ?_,
    fun j a b h => h₅ j (hi (h₆ j a) (h₆ j b) h),fun j k => ⟨_,h₆ j k,rfl⟩⟩
  · change Table.push (f a) (u a) (T a) = _
    rw [h₁ a,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,push_monic,smul_smul]
  · rw [h₂,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,push_monic,smul_smul]
  · exact (h₃ j).mul (tendsto_finsetProd _ fun k _ =>
      (hf _ (h₆ j k) _ (tendsto_pi_nhds.mp (h₄ j) k)).2)
  · exact tendsto_pi_nhds.mpr fun k => (hf _ (h₆ j k) _ (tendsto_pi_nhds.mp (h₄ j) k)).1

theorem Converges.const (hT : T₀ ∈ Clean V) : Converges l (fun _ => T₀) T₀ V := by
  refine clean_induction (p := fun T => Converges l (fun _ => T) T V) hT (fun s hs hi => ?_) ?_
    (fun _ _ h₁ h₂ => h₁.add h₂) (fun a _ h => h.smul tendsto_const_nhds)
  · let e := s.equivFin.symm
    have hw : word s = monic (fun k => (e k).val.1) (fun k => (e k).val.2) := by
      rw [word,← Finset.prod_attach]
      exact (Equiv.prod_comp e (fun v : s => (X v.val : Table))).symm
    refine ⟨Unit,inferInstance,fun _ => s.card,fun _ k => (e k).val.1,fun _ _ => 1,fun _ => 1,
      fun _ _ k => (e k).val.2,fun _ k => (e k).val.2,fun _ => ?_,?_,
      fun _ => tendsto_const_nhds,fun _ => tendsto_const_nhds,fun _ a b h => ?_,
      fun _ k => hs _ (e k).property⟩
    · rw [Fintype.sum_unique,one_smul,hw]
    · rw [Fintype.sum_unique,one_smul,hw]
    · exact e.injective (Subtype.ext (hi (e a).property (e b).property h))
  · exact ⟨Empty,inferInstance,Empty.rec,fun j => j.elim,fun _ => Empty.rec,Empty.rec,
      fun _ j => j.elim,fun j => j.elim,fun _ => by simp,by simp,fun j => j.elim,
      fun j => j.elim,fun j => j.elim,fun j => j.elim⟩

theorem Converges.sum {J : Type} (s : Finset J) {T : J → I → Table} {T₀ : J → Table}
    (h : ∀ j ∈ s, Converges l (T j) (T₀ j) V) :
    Converges l (fun a => ∑ j ∈ s, T j a) (∑ j ∈ s, T₀ j) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Converges.const (l := l) (zero_mem (Clean V))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end

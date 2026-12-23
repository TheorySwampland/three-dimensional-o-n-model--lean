module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Heavy
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Early
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Recursion

/-! Early marks for an arbitrary start weight. The heavy sites are removed by the exchange with a uniformly bounded window, and at the other sites the first mark is transferred to local starts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ φ ψ : Space → ℝ}
  {α s ρ₀ ρ₁ ρ δ C₀ : ℝ} {l A B : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞} {K : ℝ≥0∞}

theorem load_sum {I E : Type} {K : Type*} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
    {σ τ : I → ℝ≥0∞} {q : I → ℝ} (A B : List (I → ℝ≥0∞)) (T : Finset K) (w : K → I → ℝ≥0∞) :
    ∑ p ∈ T, load g σ (A ++ w p :: B) τ q = load g σ (A ++ (fun y => ∑ p ∈ T, w p y) :: B) τ q := by
  rw [load_middle]
  simp only [fun p => load_middle g (σ := σ) (τ := τ) (q := q) (A := A) (B := B) (w p)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm

/-- The first mark of a chain at the sites which are not heavy is transferred to local starts. -/
theorem Start.light_bound (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ) (hG : Regular G)
    (hκ : Base κ ρ) (hs : s ≤ ρ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ l f, Window φ s → Windows l ρ →
      Window f ρ → ∀ K, Below 𝒰
        (fun i => (M i).tell (σ i) ((M i).light (σ i) κ s K φ :: l.map (M i).mark) f)
        fun i => C * K * ((M i).read ((M i).spot κ) (φ :: l) f + (M i).read ((M i).spot φ) l f) := by
  obtain ⟨η,C,hη,hC,hn⟩ := hκ.light_near (α := α) hG hs
  refine ⟨C,hC,fun φ l f hφ hl hf K => ?_⟩
  have hfar := hσ.far_behind hM hl.reverse (Window.mono hφ hs) hf hκ.window hκ.window hη
  refine .drop (.of_forall fun i => ?_) hfar
  have h := load_compare (M i).graph (σ := (M i).raw f) (l := l.reverse.map (M i).mark)
    (φ₁ := (M i).light (σ i) κ s K φ) (τ₁ := σ i) (φ₂ := fun _ => 0) (τ₂ := σ i)
    (φ₃ := (M i).mark φ) (τ₃ := (M i).spot κ) (χ := (M i).spot φ) (ε := C*K)
    (B := (M i).far G α ρ η κ κ) (M i).nonneg fun r u y hr hq hy => by
      rw [zero_mul,zero_add]
      exact hn φ hφ (M i) (σ i) K r u y hr hq hy
  have hz : load (M i).graph ((M i).raw f) (l.reverse.map (M i).mark ++ [fun _ => 0]) (σ i)
      (M i).q = 0 := by
    rw [load_append _ (M i).nonneg]
    simp only [zero_mul,Finset.sum_const_zero]
    have := mass_scale (M i).graph (σ := (M i).raw f) (l := l.reverse.map (M i).mark) (q := (M i).q)
      (Φ := fun _ _ => 0) (fun _ => measurable_const) 0
    simpa only [zero_mul] using this
  rw [hz,zero_add] at h
  have e₁ : (M i).tell (σ i) ((M i).light (σ i) κ s K φ :: l.map (M i).mark) f =
      load (M i).graph ((M i).raw f) (l.reverse.map (M i).mark ++ [(M i).light (σ i) κ s K φ]) (σ i)
        (M i).q := by
    rw [Medium.tell,load_reverse _ (M i).nonneg,List.reverse_cons,← List.map_reverse]
  have e₂ : (M i).read ((M i).spot κ) (φ :: l) f = load (M i).graph ((M i).raw f)
      (l.reverse.map (M i).mark ++ [(M i).mark φ]) ((M i).spot κ) (M i).q := by
    rw [Medium.read,load_reverse _ (M i).nonneg,List.map_cons,List.reverse_cons,← List.map_reverse]
  have e₃ : (M i).read ((M i).spot φ) l f = load (M i).graph ((M i).raw f)
      (l.reverse.map (M i).mark) ((M i).spot φ) (M i).q := by
    rw [Medium.read,load_reverse _ (M i).nonneg,← List.map_reverse]
  rw [e₁,e₂,e₃]
  refine h.trans (add_le_add_right ?_ _)
  refine mass_mono _ (M i).nonneg fun u r _ _ => Finset.sum_le_sum fun y _ => ?_
  exact Set.indicator_le_indicator (mul_le_mul_left ((M i).light_le φ y) _)

theorem Medium.tell_split (M : Medium) {σ : M.I → ℝ≥0∞} (φ : Space → ℝ) (L : List (M.I → ℝ≥0∞))
    (f : Space → ℝ) : M.tell σ (M.mark φ :: L) f =
      M.tell σ (M.light σ κ s K φ :: L) f + M.tell σ (M.dark σ κ s K φ :: L) f := by
  have h := load_sum M.graph (σ := σ) (τ := M.raw f) (q := M.q) [] L Finset.univ
    (fun b : Bool => cond b (M.light σ κ s K φ) (M.dark σ κ s K φ))
  simp only [Fintype.univ_bool,Finset.mem_singleton,Bool.true_eq_false,not_false_eq_true,
    Finset.sum_insert,Finset.sum_singleton,Bool.cond_true,Bool.cond_false,List.nil_append,M.light_dark] at h
  exact h.symm

section
variable {T : Finset Space} {χ : Space → Space → ℝ}

theorem Cells.mark_sum (h : Cells T χ s ρ) (M : Medium) :
    (fun y => ∑ p ∈ T, M.mark (χ p) y) = M.mark (cut s ρ) := by
  funext y
  have hm : 0 < M.volume * M.time := mul_pos M.volume_pos M.time_pos
  simp only [Medium.mark]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p hp => div_nonneg ((h.window p hp).nonneg _) hm.le,
    ← Finset.sum_div,h.sum]

theorem Cells.dark_sum (h : Cells T χ s ρ₁) (M : Medium) (σ : M.I → ℝ≥0∞) (κ : Space → ℝ) :
    (fun y => ∑ p ∈ T, M.dark σ κ ρ₁ K (χ p) y) = M.dark σ κ ρ₁ K (cut s ρ₁) := by
  funext y
  by_cases hy : y ∈ M.heavy σ κ ρ₁ K
  · simp only [Medium.dark,Set.indicator_of_mem hy]
    exact congrFun (h.mark_sum M) y
  · simp only [Medium.dark,Set.indicator_of_notMem hy,Finset.sum_const_zero]
end

theorem Medium.dark_mono (M : Medium) {σ : M.I → ℝ≥0∞} {K L : ℝ≥0∞} (h : K ≤ L) (φ : Space → ℝ) :
    M.dark σ κ s L φ ≤ M.dark σ κ s K φ :=
  Set.indicator_le_indicator_of_subset (fun _ hy => ⟨hy.1,hy.2.imp h.trans_lt h.trans_lt⟩)
    fun _ => zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end

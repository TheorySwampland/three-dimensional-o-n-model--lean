module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Penalty

/-! Restrict both white channels to their own side and charge the residual energy to the inner projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

section

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Matrix Posterior.Precision

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {P I J K L A B : Type} [Fintype P] [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype A] [Fintype B]

open Displacement.Report.Gaussian

local instance notes_table_standard (D : Type) [Fintype D] : StandardBorelSpace (D → ℝ) := by
  have : Countable D := inferInstance
  exact StandardBorelSpace.pi_countable

abbrev Notes (S : Finset Site) (I A B : Type) :=
  ((Pattern 2 S × Noise I) × (A → ℝ)) × (B → ℝ)

local instance notes_standard (S : Finset Site) (I A B : Type)
    [Fintype I] [Fintype A] [Fintype B] : StandardBorelSpace (Notes S I A B) := by
  have : StandardBorelSpace (Pattern 2 S × Noise I) := StandardBorelSpace.prod
  have : StandardBorelSpace ((Pattern 2 S × Noise I) × (A → ℝ)) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

variable (μ : Grid.Law) (S U V : Finset Site)
    {E F : Finset Site} {G : PanelIndex I A B → Observable}
    {X : K × Fin 2 → Observable} {Y : L × Fin 2 → Observable}

def notes (p : Pattern 2 S × (PanelIndex I A B → ℝ)) : Notes S I A B :=
  (((p.1,p.2 ∘ Sum.inl),fun a => p.2 (.inr (.inl a))),fun b => p.2 (.inr (.inr b)))

omit [Fintype I] [Fintype A] [Fintype B] in
theorem measurable_notes : Measurable (notes (I := I) (A := A) (B := B) S) :=
  ((measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply (Sum.inl i)).comp measurable_snd)).prodMk
    (Measurable.of_eval fun a => (measurable_pi_apply (Sum.inr (Sum.inl a))).comp
      measurable_snd)).prodMk
    (Measurable.of_eval fun b => (measurable_pi_apply (Sum.inr (Sum.inr b))).comp
      measurable_snd)

def padLeft (p : (Pattern 2 S × Noise I) × (A → ℝ)) (i : PanelIndex I A B) : ℝ :=
  Sum.elim p.1.2 (Sum.elim p.2 0) i

def padRight (p : (Pattern 2 S × Noise I) × (B → ℝ)) (i : PanelIndex I A B) : ℝ :=
  Sum.elim p.1.2 (Sum.elim 0 p.2) i

omit [Fintype I] [Fintype A] [Fintype B] in
theorem measurable_padLeft : Measurable (padLeft (I := I) (A := A) (B := B) S) := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | (a | b)
  · exact (measurable_pi_apply i).comp measurable_fst.snd
  · exact (measurable_pi_apply a).comp measurable_snd
  exact measurable_const

omit [Fintype I] [Fintype A] [Fintype B] in
theorem measurable_padRight : Measurable (padRight (I := I) (A := A) (B := B) S) := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | (a | b)
  · exact (measurable_pi_apply i).comp measurable_fst.snd
  · exact measurable_const
  exact (measurable_pi_apply b).comp measurable_snd

private theorem outer_le [DecidableEq (L × Fin 2)] {N : Matrix (L × Fin 2) (PanelIndex I A B) ℝ}
    (hy : ∀ i, Measurable (Y i)) (hg : ∀ i, Measurable (G i))
    (hn : N * Nᵀ = 1) (hna : ∀ l a, N l (.inr (.inl a)) = 0)
    {R : SpinConfiguration 2 → PanelIndex I A B → ℝ} (hR : Measurable R)
    (hr : DependsOn R (E : Set Site)) (ho : ∀ σ, N *ᵥ R σ = 0)
    (ht : ∀ σ, Precision.signal G σ = Nᵀ *ᵥ Precision.signal Y σ + R σ) :
    excess (folded μ S U V G).fst measurable_right ≤ trueInfo μ S V E Y := by
  let f (p : (Pattern 2 S × (PanelIndex I A B → ℝ)) × Pattern 2 E) := notes S p.1
  let g (p : (Pattern 2 S × Noise I) × (B → ℝ)) := (p.1.1,N *ᵥ padRight S p)
  have hf : Measurable f := (measurable_notes S).comp measurable_fst
  have hgm : Measurable g := measurable_fst.fst.prodMk
    ((measurable_matrix N).comp (measurable_padRight S))
  have h (p) : g (right (f p)) = (p.1.1,N *ᵥ p.1.2) := by
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [g,right,f,notes,padRight,mulVec,dotProduct,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,Function.comp_apply,hna,zero_mul]

  refine (excess_congr measurable_right ?_).trans_le
    (readout_le μ S V E hy hg hn hR hr ho ht hf measurable_right hgm h)
  rw [folded,Measure.fst,Measure.map_map measurable_fst (measurable_foldReport S U V hg)]
  rfl

private theorem inner_le [DecidableEq (K × Fin 2)] {M : Matrix (K × Fin 2) (PanelIndex I A B) ℝ}
    (hx : ∀ i, Measurable (X i)) (hg : ∀ i, Measurable (G i))
    (hM : M * Mᵀ = 1) (hmb : ∀ k b, M k (.inr (.inr b)) = 0)
    {R : SpinConfiguration 2 → PanelIndex I A B → ℝ} (hR : Measurable R)
    (hr : DependsOn R (F : Set Site)) (ho : ∀ σ, M *ᵥ R σ = 0)
    (ht : ∀ σ, Precision.signal G σ = Mᵀ *ᵥ Precision.signal X σ + R σ)
    (hv : V ⊆ F) :
    excess (folded μ S U V G) measurable_left ≤ trueInfo μ S U F X := by

  let f (p : (Pattern 2 S × (PanelIndex I A B → ℝ)) × Pattern 2 F) :=
    (notes S p.1,fun i : ↥V => p.2 ⟨i.val,hv i.property⟩)
  let g (p : (Pattern 2 S × Noise I) × (A → ℝ)) := (p.1.1,M *ᵥ padLeft S p)
  have hf : Measurable f := ((measurable_notes S).comp measurable_fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)
  have hgm : Measurable g := measurable_fst.fst.prodMk
    ((measurable_matrix M).comp (measurable_padLeft S))
  have h (p) : g (left (f p)) = (p.1.1,M *ᵥ p.1.2) := by
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [g,left,f,notes,padLeft,mulVec,dotProduct,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,Function.comp_apply,hmb,zero_mul]
  have : StandardBorelSpace (Notes S I A B × Pattern 2 V) :=
    StandardBorelSpace.prod
  exact readout_le μ S U F hx hg hM hR hr ho ht hf measurable_left hgm h

theorem sides [DecidableEq (K × Fin 2)] [DecidableEq (L × Fin 2)]
    (M : Matrix (K × Fin 2) (PanelIndex I A B) ℝ)
    (N : Matrix (L × Fin 2) (PanelIndex I A B) ℝ)
    (hM : M * Mᵀ = 1) (hN : N * Nᵀ = 1) (hMN : M * Nᵀ = 0)
    (hmb : ∀ k b, M k (.inr (.inr b)) = 0) (hna : ∀ l a, N l (.inr (.inl a)) = 0)
    (hx : ∀ k, Continuous (X k)) (hy : ∀ l, Continuous (Y l))
    (hxe : ∀ k, DependsOn (X k) (E : Set Site))
    (hyf : ∀ l, DependsOn (Y l) (F : Set Site)) (hv : V ⊆ F) :
    let W := folded μ S U V (White.joined M N X Y)
    excess W.fst measurable_right ≤ trueInfo μ S V E Y ∧
      excess W measurable_left ≤ trueInfo μ S U F X := by
  let T := White.joined M N X Y
  have hx' := fun i => (hx i).measurable
  have hy' := fun i => (hy i).measurable
  have ht : ∀ i, Measurable (T i) := fun i => (White.continuous_joined M N hx hy i).measurable
  have ho : N * Mᵀ = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using
      congrArg Matrix.transpose hMN

  constructor
  · refine outer_le μ S U V hy' ht hN hna
      ((measurable_matrix Mᵀ).comp (measurable_signal hx')) ?_ ?_ ?_
    · intro σ τ he
      exact congrArg (Mᵀ *ᵥ ·) (show Precision.signal X σ = Precision.signal X τ from
        funext fun k => hxe k he)
    · intro σ
      simp only [Function.comp_apply,mulVec_mulVec,ho,zero_mulVec]
    · intro σ
      exact add_comm (Mᵀ *ᵥ Precision.signal X σ) (Nᵀ *ᵥ Precision.signal Y σ)
  · refine inner_le μ S U V hx' ht hM hmb
      ((measurable_matrix Nᵀ).comp (measurable_signal hy')) ?_ ?_ (fun _ => rfl) hv
    · intro σ τ he
      exact congrArg (Nᵀ *ᵥ ·) (show Precision.signal Y σ = Precision.signal Y τ from
        funext fun l => hyf l he)
    · intro σ
      simp only [Function.comp_apply,mulVec_mulVec,hMN,zero_mulVec]

end

section

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Matrix Posterior.Precision

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {P I J K L A B : Type} [Fintype P] [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype A] [Fintype B]

theorem private_bound (μ : Grid.Law) (S U V E F : Finset Site)
    {X : K × Fin 2 → Observable} {Y : L × Fin 2 → Observable}
    {G : P → Observable} {T : I × Fin 2 → Observable}
    (hG : ∀ p, Measurable (G p))
    (hx : ∀ k, Continuous (X k)) (hy : ∀ l, Continuous (Y l))
    (hxe : ∀ k, DependsOn (X k) (E : Set Site))
    (hyf : ∀ l, DependsOn (Y l) (F : Set Site)) (hv : V ⊆ F)
    (D : Matrix (K × Fin 2) (I × Fin 2) ℝ)
    (R : Matrix (L × Fin 2) (I × Fin 2) ℝ)
    (hd : ∀ i j, i ≠ j → (Dᵀ * D) i j = 0)
    (hr : ∀ i j, i ≠ j → (Rᵀ * R) i j = 0)
    (hdd : ∀ i, (Dᵀ * D) i i ≤ 1) (hrr : ∀ i, (Rᵀ * R) i i ≤ 1)
    (hdr : D * Rᵀ = 0)
    (e : P ≃ ((K × Fin 2) ⊕ (L × Fin 2))) (hz : ∀ σ,
      Precision.signal G σ = Sum.elim (Precision.signal X σ) (Precision.signal Y σ) ∘ e)
    (ht : T = White.joined D R X Y) :
    trueInfo μ S U V T ≤ ENNReal.ofReal (difference μ S G X D / 2) +
      trueInfo μ S U F X + trueInfo μ S V E Y := by

  classical
  obtain ⟨M,N,hM,hN,hMN,hmd,hnr,hmb,hna⟩ := Merge.pair D R hd hr hdd hrr hdr
  let H := White.joined M N X Y
  have hh : ∀ i, Measurable (H i) := fun i => (White.continuous_joined M N hx hy i).measurable
  have he : (fun i => H (.inl i)) = T := by
    rw [ht]
    funext i σ
    simp only [H,White.joined,Pi.add_apply,White.project,mulVec,dotProduct,transpose_apply,hmd,hnr]
  have h₀ := (excess_congr measurable_fst (folded_fst μ S U V hh)).trans_le
    (White.cost μ S hG hx hy M N D e hz hM hN hMN hmd hmb hna)
  obtain ⟨h₁,h₂⟩ := sides μ S U V M N hM hN hMN hmb hna hx hy hxe hyf hv
  rw [← he,← folded_excess μ S U V hh]
  exact (excess_chain _).trans
    ((add_le_add (add_le_add h₀ h₁) h₂).trans_eq (add_right_comm ..))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end

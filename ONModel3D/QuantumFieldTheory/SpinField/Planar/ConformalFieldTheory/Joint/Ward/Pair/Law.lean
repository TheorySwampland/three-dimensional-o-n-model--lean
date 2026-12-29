module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Pair.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Flux.Basis

/-! # The local law passes from the pairs to the replaced label

Both legs of a small pair see the same constant of the cutoff. The sum
of all variations of a pair word is zero, which moves the action on the
legs to the other insertions before the width tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

variable {G : Mixed} {ι : Type} [Fintype ι] {n : ℕ} {m : Label}
  {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {D : Pairs ι}

theorem Pairs.Splits.localLaw (hD : D.Splits G m) (hs : IsSplit Δ Bj Bt P Q G)
    (hc : PrimaryCovariance G (CurrentStressKernel.dimension fun _ => Δ)
      CurrentStressKernel.transform)
    (l : Fin n → Label) (hl : ∀ k, LocalLaw G Δ (D.word l k)) :
    LocalLaw G Δ (Fin.cons m l) := by
  intro x hx g f c hf hf' he
  have h₁ := hD.charge_tendsto hs g l hx hf hf' he
  have h₂ : Tendsto (fun h => ∑ j : Fin n, (c j.succ - c 0) *
      ∑ k, D.factor k h * response G Δ g (D.word l k) (D.point h x k) j.succ.succ) (𝓝[>] 0)
      (𝓝 (∑ j : Fin n, (c j.succ - c 0) * response G Δ g (Fin.cons m l) x j.succ)) :=
    tendsto_finsetSum _ fun j _ => (hD.response_tendsto hs.polarized g l hx j).const_mul _
  have h₃ : ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∑ k, D.factor k h * charge G g (D.word l k) (D.point h x k) f =
        ∑ j : Fin n, (c j.succ - c 0) *
          ∑ k, D.factor k h * response G Δ g (D.word l k) (D.point h x k) j.succ.succ := by
    filter_upwards [D.distinct hx, D.captured he] with h hi hq
    have hk (k : ι) : charge G g (D.word l k) (D.point h x k) f =
        ∑ j : Fin n, (c j.succ - c 0) *
          response G Δ g (D.word l k) (D.point h x k) j.succ.succ := by
      have hz := sum_response hs.polarized hc g (D.word l k) (hi k)
      rw [hl k _ (hi k) g f _ hf hf' (hq k)]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hz ⊢
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination c 0 * hz
    simp only [hk, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [tendsto_nhds_unique (h₁.congr' h₃) h₂]
  have hz := sum_response hs.polarized hc g (Fin.cons m l) hx
  rw [Fin.sum_univ_succ] at hz ⊢
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination -c 0 * hz

/-- The local law on all magnetic words gives the local law on every
mixed word, one current or stress tensor at a time. -/
theorem local_law (hs : IsSplit Δ Bj Bt P Q G)
    (hc : PrimaryCovariance G (CurrentStressKernel.dimension fun _ => Δ)
      CurrentStressKernel.transform)
    (hb : ∀ n (m : Fin n → Fin 2), LocalLaw G Δ fun i => spin (m i)) :
    ∀ n (l : Fin n → Label), LocalLaw G Δ l := by
  have hu {k : ℕ} (s t : Label) (l : Fin k → Label) :
      Function.update (Fin.cons t l : Fin (k+1) → Label) 0 s = Fin.cons s l :=
    Fin.update_cons_zero _ _ _
  refine Conserved.word_induction (fun s => ∃ a, spin a = s) (fun _ l => LocalLaw G Δ l)
    ?_ ?_ ?_
  · intro n l h
    choose m hm using h
    rw [← show (fun i => spin (m i)) = l from funext hm]
    exact hb n m
  · intro n l π h
    have ht := localLaw_permute hs.permutation h π.symm
    rwa [show (l ∘ π) ∘ π.symm = l from funext fun i => by simp] at ht
  · intro n l s _ h₁ h₂
    have h₂' (a b : Fin 2) : LocalLaw G Δ (Fin.cons (spin a) (Fin.cons (spin b) l)) :=
      h₂ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    rcases s with (s | ⟨⟨⟩, v⟩) | A
    · rw [← hu _ (spin 0) l]
      refine localLaw_spin hs.polarized (fun a => ?_) s
      rw [hu]
      exact h₁ _ ⟨a, rfl⟩
    · change LocalLaw G Δ (Fin.cons (axial v) l)
      rw [← hu _ (spin 0) l]
      refine localLaw_axial hs.polarized (fun a => ?_) v
      rw [hu]
      exact (currentPairs_splits hs (Stress.WardFlux.Chart.radius_axis a)).localLaw hs hc l
        fun k => h₂' _ _
    · rw [← hu _ (spin 0) l]
      refine localLaw_tensor hs (fun B hB => ?_) A
      rw [hu]
      exact (tensorPairs_splits hs hB).localLaw hs hc l fun k => h₂' _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyPartition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TwoPoint

/-! The free graph uses precisely the internal, positively indexed lattice
bonds. In particular its unit-radius response tends to the full dot-product
two-point function in the XY free state at the **same** temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped Topology InnerProductSpace

variable {β : ℝ} (hβ : 0 ≤ β)

/-- A free region contains no bond to any exterior spin. -/
def freeGraph (Λ : Finset Site) : Graph ↥Λ ↥(Current.internalBonds Λ) where
  left e := ⟨e.val.1,(Current.mem_internal.mp e.property).1⟩
  right e := ⟨target e.val,(Current.mem_internal.mp e.property).2⟩
  coupling _ := β
  nonneg _ := hβ

variable (Λ : Finset Site)

theorem freeGraph_charge :
    (freeGraph hβ Λ).charge = bondCharge Λ ∘ Current.internalLift (Finset.Subset.refl Λ) := by
  funext e
  obtain ⟨hx,hy⟩ := Current.mem_internal.mp e.property
  apply DFunLike.ext
  intro z
  exact (Current.bondCharge_apply (Current.internalLift (Finset.Subset.refl Λ) e)
    hx hy z).symm

theorem freeGraph_vacuum : vacuum (freeGraph hβ Λ) 1 = Current.freePartition β Λ := by
  have h := Current.partition_internal .blue β (Finset.Subset.refl Λ)
  rw [Current.interaction_internal] at h
  rw [vacuum,Graph.weaken_one,freeGraph_charge]
  exact h

theorem freeGraph_fourier (p : Charge ↥Λ) :
    fourier (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling p =
      (moment (freeLaw β Λ) p).re := by
  have h := Current.fourier_internal .blue β (Finset.Subset.refl Λ) p
  have he : extendCharge (Finset.Subset.refl Λ) p = p :=
    DFunLike.ext _ _ fun _ => rfl
  rw [Current.interaction_internal,he] at h
  rw [freeGraph_charge,freeLaw_moment β (Finset.Subset.refl Λ),he]
  exact h

theorem freeGraph_response (a b : ↥Λ) :
    response (freeGraph hβ Λ) 1 a b =
      ∫ σ, ⟪(σ a.val).val,(σ b.val).val⟫_ℝ ∂(freeLaw β Λ).toMeasure := by
  rw [response_one,freeGraph_fourier,← readings_charge_one,readings]
  apply integral_congr_ae
  filter_upwards with σ
  rw [inner_eq]
  change re (point (σ a.val) / point (σ b.val) * 1) = _
  rw [mul_one]

theorem freeGraph_pairResponse (a b x : ↥Λ) :
    pairResponse (freeGraph hβ Λ) 1 a b x =
      (moment (freeLaw β Λ) (evaluation a * evaluation b / evaluation x ^ 2)).re := by
  simp only [pairResponse_eq,Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul,
    freeGraph_fourier]

/-- A nonzero jump rate in a free region is a nearest-neighbor step. -/
theorem freeGraph_jump {a b : ↥Λ} (hj : (freeGraph hβ Λ).jump a b ≠ 0) :
    ∃ i : Fin 3, b.val = a.val + Pi.single i 1 ∨ a.val = b.val + Pi.single i 1 := by
  obtain ⟨⟨e,d⟩,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  split at h
  · rename_i hd
    obtain ⟨rfl,rfl⟩ := hd
    refine ⟨e.val.2,?_⟩
    cases d
    · exact .inl rfl
    · exact .inr rfl
  · exact (h rfl).elim

/-- Extend the finite response by zero until the endpoints enter the volume. -/
def freeResponse (a b : Site) : ℝ :=
  if h : a ∈ Λ ∧ b ∈ Λ then response (freeGraph hβ Λ) 1 ⟨a,h.1⟩ ⟨b,h.2⟩ else 0

theorem freeResponse_of_mem {a b : Site} (ha : a ∈ Λ) (hb : b ∈ Λ) :
    freeResponse hβ Λ a b =
      ∫ σ, ⟪(σ a).val,(σ b).val⟫_ℝ ∂(freeLaw β Λ).toMeasure := by
  rw [freeResponse,dite_eq_left ⟨ha,hb⟩,freeGraph_response]

theorem tendsto_freeResponse {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) (a b : Site) :
    Tendsto (fun i => freeResponse hβ (Ω i) a b) l
      (𝓝 (spinTwoPoint (freeState β) (b-a))) := by
  rw [← integral_spin_inner_eq (freeState_stationary hβ) a b]
  have hc := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,continuous_spin_inner 2 a b⟩ : C(SpinConfiguration 2,ℝ))
  refine ((hc.tendsto _).comp (tendsto_freeLaw hβ hΩ)).congr' ?_
  filter_upwards [hΩ {a,b}] with i hi
  exact (freeResponse_of_mem hβ _ (hi (by simp : a ∈ ({a,b} : Finset Site)))
    (hi (by simp : b ∈ ({a,b} : Finset Site)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end

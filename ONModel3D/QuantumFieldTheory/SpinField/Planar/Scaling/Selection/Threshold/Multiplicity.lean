module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Comparison
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Tactic.Choose

/-! Upper semicontinuity of the invariant magnetic multiplicity at three.
A nonmagnetic excited state at energy three is allowed. The low-band
comparison prevents its entire charge from entering the magnetic space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

open Filter Set TopologicalSpace
open scoped Topology InnerProductSpace

namespace Fiber

theorem exists_frame (P : Fiber) {k : ℕ} (hk : k ≤ P.multiplicity) :
    ∃ v : Fin k → P.E, (∀ i, v i ∈ P.cubic) ∧ Orthonormal ℝ v := by
  let B := stdOrthonormalBasis ℝ P.cubic
  have h := B.orthonormal.comp (Fin.castLE hk) (Fin.castLE_injective hk)
  exact ⟨_, fun i => (B (Fin.castLE hk i)).property, h.comp_linearIsometry P.cubic.subtypeₗᵢ⟩

theorem le_multiplicity (P : Fiber) {k : ℕ} {v : Fin k → P.E}
    (hv : ∀ i, v i ∈ P.cubic) (ho : Orthonormal ℝ v) : k ≤ P.multiplicity := by
  have hi : LinearIndependent ℝ (fun i => (⟨v i, hv i⟩ : P.cubic)) :=
    LinearIndependent.of_comp P.cubic.subtype ho.linearIndependent
  simpa only [Fintype.card_fin, multiplicity] using hi.fintype_card_le_finrank

end Fiber

namespace Comparison

variable {P : Fiber} {Q : ℕ → Fiber} {M : ℝ} (c : Comparison P Q M)

/-- Any charged component at energy three has a strictly lower bottom
when cubic bottoms are absent. Each such charge stays active, so its
projection on a moving magnetic vector vanishes eventually. -/
theorem magnetic_limit (hM : 3 ≤ M) (hne : 3 ∉ P.bottoms)
    {x : ∀ n, (Q n).E} (hx : OnBand Q M x) (hm : ∀ n, x n ∈ (Q n).magnetic)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {v : P.E} (he : v ∈ level P.heat 3)
    (hv : Tendsto (fun j => (c.change (σ j)).move (x (σ j))) atTop (𝓝 v)) :
    v ∈ P.magnetic := by
  apply P.mem_magnetic.mpr
  intro χ
  by_contra hχ
  have hlow := (P.bottom_le he hχ).lt_of_ne (fun h => hne ⟨χ, h⟩)
  have hactive := hσ.eventually (c.active hM hlow)
  have hn := (((P.project χ).continuous.tendsto v).comp hv).eventually_ne hχ
  obtain ⟨j, hj, hnj⟩ := (hactive.and hn).exists
  exact hnj (((c.change (σ j)).fixed _ (hx _).1).mp (hm _) χ hj)

include c in
/-- The table may contain different moving energies approaching three.
Taking the same subsequence for all rows preserves all pairings. -/
theorem frame_limit (hM : 3 ≤ M) (hne : 3 ∉ P.bottoms)
    {k : ℕ} (x : ∀ n, Fin k → (Q n).E) (d : ℕ → Fin k → ℝ)
    (ho : ∀ n, Orthonormal ℝ (x n))
    (hmag : ∀ n i, x n i ∈ (Q n).magnetic)
    (hinv : ∀ n i, x n i ∈ (Q n).invariant)
    (he : ∀ n i, x n i ∈ level (Q n).heat (d n i))
    (hd : ∀ n i, d n i ≤ M) (ht : ∀ i, Tendsto (fun n => d n i) atTop (𝓝 3)) :
    k ≤ P.multiplicity := by
  have hx (i : Fin k) : OnBand Q M (fun n => x n i) := fun n =>
    ⟨level_le_band (hd n i) (he n i), (ho n).1 i⟩
  obtain ⟨σ, v, hσ, hv⟩ := c.extract x hx
  have hs := hσ.tendsto_atTop
  refine P.le_multiplicity (v := v) ?_ ⟨fun i => (hv i).2.1, ?_⟩
  · intro i
    have hl := (hv i).2.2
    have hlevel := c.level_of_tendsto (hx i) (ht i) (fun n => he n i) hs hl
    exact ⟨⟨c.magnetic_limit hM hne (hx i) (fun n => hmag n i) hs hlevel hl,
      (c.invariant _ (hx i) (fun n => hinv n i)).mem P.invariant_closed hs hl⟩, hlevel⟩
  · intro i j hij
    refine tendsto_nhds_unique_of_eventuallyEq
      (((hv i).2.2).inner (𝕜 := ℝ) (hv j).2.2) tendsto_const_nhds ?_
    exact Eventually.of_forall fun n => ((c.change (σ n)).inner _ (hx i _).1 _ (hx j _).1).trans
      ((ho (σ n)).2 hij)

end Comparison

namespace Stable

variable {X : Type*} [TopologicalSpace X] {F : X → Fiber}

/-- If at least `k` invariant magnetic states have energy three all
along the sequence, then the limiting law carries at least `k`. -/
theorem multiplicity_limit (h : Stable F) {p : X} (hne : 3 ∉ (F p).bottoms)
    {q : ℕ → X} (hq : Tendsto q atTop (𝓝 p))
    {k : ℕ} (hk : ∀ n, k ≤ (F (q n)).multiplicity) : k ≤ (F p).multiplicity := by
  choose x hx ho using fun n => (F (q n)).exists_frame (hk n)
  obtain ⟨σ, _, M, hM, ⟨c⟩⟩ := h p q hq 3
  exact c.frame_limit hM hne (fun n => x (σ n)) (fun _ _ => 3) (fun n => ho (σ n))
    (fun n i => (hx (σ n) i).1.1) (fun n i => (hx (σ n) i).1.2)
    (fun n i => (hx (σ n) i).2) (fun _ _ => hM) (fun _ => tendsto_const_nhds)

theorem upperSemicontinuousAt [FirstCountableTopology X] (h : Stable F)
    {p : X} (hne : 3 ∉ (F p).bottoms) :
    UpperSemicontinuousAt (fun q => (F q).multiplicity) p := by
  apply UpperSemicontinuousAt.of_frequently
  intro k hk
  obtain ⟨q, hq, hqk⟩ := frequently_iff_seq_forall.mp hk
  exact h.multiplicity_limit hne hq hqk

end Stable
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

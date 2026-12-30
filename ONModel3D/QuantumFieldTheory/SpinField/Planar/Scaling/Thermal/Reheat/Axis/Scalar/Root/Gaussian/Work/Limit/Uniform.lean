module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Limit.Level

/-! Thermal readings approach the limiting tensor uniformly on compact separated configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open Stress.Fixed.Construction.Mesh
open NonGaussian QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le)
open Read (Apart)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C ρ : ℝ}

private theorem compact_limit {E U : Type*} [MetricSpace E] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ∀ x ∈ K, ContinuousAt f x) {x : ℕ → U → E} {g : ℕ → U → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ y ∈ K, ∃ V, |V - f y| ≤ ε/2 ∧
      ∀ (s : ℕ → ℕ) (w : ℕ → U), Tendsto s atTop atTop →
        Tendsto (fun i => x (s i) (w i)) atTop (𝓝 y) →
        Tendsto (fun i => g (s i) (w i)) atTop (𝓝 V)) :
    ∀ᶠ i in atTop, ∀ w, x i w ∈ K → |g i w - f (x i w)| ≤ ε := by
  by_contra! h
  have bad (k : ℕ) : ∃ i ≥ k, ∃ w, x i w ∈ K ∧ ε < |g i w - f (x i w)| := by
    obtain ⟨i,⟨w,hw,hg⟩,hi⟩ := (h.and_eventually (eventually_ge_atTop k)).exists
    exact ⟨i,hi,w,hw,hg⟩
  choose i hi w hw hg using bad
  obtain ⟨y,hy,t,ht,hl⟩ := hK.tendsto_subseq hw
  obtain ⟨V,hV,hlim⟩ := ha y hy
  have hs : Tendsto (i ∘ t) atTop atTop :=
    (tendsto_atTop_mono hi tendsto_id).comp ht.tendsto_atTop
  have hle := ((hlim _ (w ∘ t) hs hl).sub ((hf y hy).tendsto.comp hl)).abs
  obtain ⟨k,hk⟩ := (hle.eventually_le_const (hV.trans_lt (half_lt_self hε))).exists
  exact (hg (t k)).not_ge hk

theorem Sequence.uniform (r : Sequence S Q) {K : Set (FieldLaw 2)} {H : ℝ}
    (h : d.Settled S K H 0 1) (hH : 0 ≤ H)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Y ∈ K, ∀ t : ℝ, action t Y ∈ K)
    (hQ : Q ∈ K) (hf : Motion.Regular (d.limitTensor S Q)) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    {U : Set (Config 2 m)} (hu : IsCompact U) (hap : ∀ y ∈ U, Apart (2*ρ) y)
    (l : Fin m → Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ p q : Fin 3, ∀ w : Fin m → Site,
      position (mesh (r.n i)) ∘ w ∈ U →
        |entry (r.b i) (r.z i) (r.table d j i p q) l w -
          d.limitTensor S Q m l (position (mesh (r.n i)) ∘ w) p q 0| ≤ ε := by
  obtain ⟨B,q,γ,hB,hq,hγ,hch⟩ := d.changes_of_settled h hH one_pos
  filter_upwards [d.level_tail hch hB hq hγ hS hg hη hc hC hK hKi hρ hρ' m (half_pos hε),
    d.size_eventually (r := 1) hρ] with j hj hs
  refine eventually_all.mpr fun p => eventually_all.mpr fun t =>
    compact_limit (x := fun i (w : Fin m → Site) => position (mesh (r.n i)) ∘ w)
      (f := fun y => d.limitTensor S Q m l y p t 0)
      (g := fun i w => entry (r.b i) (r.z i) (r.table d j i p t) l w) hu ?_ hε ?_
  · intro y hy
    have hy' := hap y hy
    have hi : Function.Injective (Fin.cons (0:Point 2) y) := by
      refine Fin.cons_injective_iff.mpr ⟨?_,?_⟩
      · rintro ⟨i,hi⟩
        have := hy'.1 i
        rw [hi,norm_zero] at this
        linarith
      intro i k he
      by_contra hne
      have := hy'.2 i k hne
      rw [he,sub_self,norm_zero] at this
      linarith
    exact (hf l y 0 hi p t).comp (x := y) (f := fun y => (y,(0:Point 2)))
      (continuous_id.prodMk continuous_const).continuousAt
  intro y hy
  obtain ⟨V,hV,hlim⟩ := r.level hS hg hη hc hC hρ hρ' hs l (hap y hy) p t
  refine ⟨V,?_,hlim⟩
  have hz : Root.relative y 0 = y := funext fun _ => sub_zero _
  simpa only [Design.limitTensor,hz] using hj Q hQ m le_rfl l y (hap y hy) p t V hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end

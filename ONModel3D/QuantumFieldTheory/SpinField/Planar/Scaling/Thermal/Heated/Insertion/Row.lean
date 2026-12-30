module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Reduce

/-! The covariance of a bond with a magnetic word in a row converges along
moving data at every good dose. The limit is common to two meshes and does
not see the direction of the bond. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Exterior hiding insertion truncate
open Exterior.Forest (pinnedSites)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {Q : FieldLaw 2}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {k : ℕ} {X : Config 2 (k+k)}
    {Z : Config 2 1} {e e' : Fin 1 → Fin 3} {z z' : ℕ → Fin 1 → LatticeBond}
    {w w' : ℕ → Config 2 (k+k)}

theorem common_limit {f g : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ x : ℝ, ∀ᶠ i in atTop, |f i - x| ≤ ε ∧ |g i - x| ≤ ε) :
    ∃ x, Tendsto f atTop (𝓝 x) ∧ Tendsto g atTop (𝓝 x) := by
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨x,hx⟩ := h (ε/3) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hx
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    have h₁ := (hN i hi).1
    have h₂ := (hN j hj).1
    rw [abs_sub_comm] at h₂
    linarith only [abs_sub_le (f i) x (f j),h₁,h₂,he]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,hx,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨y,hy⟩ := h (ε/4) (by positivity)
  filter_upwards [hy,Metric.tendsto_nhds.mp hx (ε/4) (by positivity)] with i hi hi'
  rw [Real.dist_eq] at hi' ⊢
  have h₁ := hi.1
  rw [abs_sub_comm] at h₁
  linarith only [abs_sub_le (g i) y x,abs_sub_le y (f i) x,hi.2,h₁,hi',he]

private theorem positions_moving (hs : StrictMono u) (h : Approach u hu Z e X z w) :
    Tendsto (fun i j => Stress.position (reciprocal (u i) (hu i))
      (Fin.append (z i) (pinnedSites (u i) (hu i) (w i)) j).1) atTop (𝓝 (Fin.append Z X)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact tendsto_pi_nhds.mp h.bonds.2 j
  | right j =>
    simp only [Fin.append_right]
    have ha : Tendsto (fun i => (reciprocal (u i) (hu i)).val) atTop (𝓝 0) :=
      vanishing_reciprocal hs hu
    refine (tendsto_pi_nhds.mp h.sites j).congr_dist
      (squeeze_zero (fun i => dist_nonneg) (fun i => ?_) ha)
    rw [dist_comm]
    exact rounded_dist (reciprocal (u i) (hu i)) (w i j)

theorem Base.row_limit (h : Base ν S hS p) (hm : h.Mesh Q u hu) (hm' : h.Mesh Q v hv)
    (hi : Function.Injective (Fin.append Z X)) (hb : ∀ i, ‖Fin.append Z X i‖ < 1)
    (ha : Approach u hu Z e X z w) (ha' : Approach v hv Z e' X z' w') {b : ℕ → ℕ → ℝ}
    (hbu : ∀ M, Controlled (fun i => dressed ν (Unit.T ν) (M+1) (u i) 12 1) (b M))
    (hbv : ∀ M, Controlled (fun i => dressed ν (Unit.T ν) (M+1) (v i) 12 1) (b M))
    {t : ℝ} (ht : ∀ M, total (b M) t ≠ 0) {s s' : ℕ → ℝ} (hs₀ : ∀ᶠ i in atTop, 0 ≤ s i)
    (hs₀' : ∀ᶠ i in atTop, 0 ≤ s' i) (hs : Tendsto s atTop (𝓝 t)) (hs' : Tendsto s' atTop (𝓝 t)) :
    ∃ c : ℝ, Tendsto (fun i => rowed ν S p (u i) (hu i) (s i) (z i) (w i)) atTop (𝓝 c) ∧
      Tendsto (fun i => rowed ν S p (v i) (hv i) (s' i) (z' i) (w' i)) atTop (𝓝 c) := by
  obtain ⟨k₀,C,hC,hf⟩ := h.flow
  obtain ⟨δ,hδ,hδ',hsp⟩ := spaced_moving hu hi hb
  obtain ⟨η,hη,hη',hsp'⟩ := spaced_moving hv hi hb
  let L := |t| + 1
  have hL : 0 ≤ L := by unfold L; positivity
  have hinside {q : ℕ → ℝ} (hq₀ : ∀ᶠ i in atTop, 0 ≤ q i) (hq : Tendsto q atTop (𝓝 t)) :
      ∀ᶠ i in atTop, q i ∈ Set.Icc 0 L := by
    filter_upwards [hq₀,hq.eventually_le_const (show t < L by
      unfold L; linarith only [le_abs_self t])] with i h₁ h₂
    exact ⟨h₁,h₂⟩
  refine common_limit fun ε hε => ?_
  have h₁ := reduce h.free hS h.nonzero h.recovers h.oneArm hC hf hL hδ hδ' k (half_pos hε)
  have h₂ := reduce h.free hS h.nonzero h.recovers h.oneArm hC hf hL hη hη' k (half_pos hε)
  obtain ⟨M,h₁,h₂⟩ := (h₁.and h₂).exists
  obtain ⟨c,hc,hc'⟩ := (h.meshes hm hm').table_limit M hi hb ha ha' (hbu M) (hbv M) (ht M) hs hs'
  refine ⟨c,?_⟩
  filter_upwards [hm.1.tendsto_atTop.eventually h₁,hm'.1.tendsto_atTop.eventually h₂,
    hsp _ (positions_moving hm.1 ha),hsp' _ (positions_moving hm'.1 ha'),hinside hs₀ hs,
    hinside hs₀' hs',Metric.tendsto_nhds.mp hc _ (half_pos hε),
    Metric.tendsto_nhds.mp hc' _ (half_pos hε)] with i i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈
  have j₁ := i₁ (hu i) _ i₅ (z i) (w i) i₃
  have j₂ := i₂ (hv i) _ i₆ (z' i) (w' i) i₄
  rw [Real.dist_eq] at i₇ i₈
  rw [abs_sub_comm] at j₁ j₂
  have l₁ := abs_sub_le (rowed ν S p (u i) (hu i) (s i) (z i) (w i))
    (tabled ν S p M (u i) (hu i) (s i) (z i) (w i)) c
  have l₂ := abs_sub_le (rowed ν S p (v i) (hv i) (s' i) (z' i) (w' i))
    (tabled ν S p M (v i) (hv i) (s' i) (z' i) (w' i)) c
  exact ⟨by linarith only [l₁,j₁,i₇],by linarith only [l₂,j₂,i₈]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Quotient

/-! Comparison on an open dose interval. The two critical meshes
can be thinned before the dose is chosen. The support radius is
chosen only after extracting the corresponding homogeneous limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Dose (OneArm)
open Heat.Sign (cosine)
open Reheat.Reconstruction (ends)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {u v : ℕ → ℕ} {k : ℕ} {t q d : ℝ} {P Q R : FieldLaw 2} {X : Config 2 (k+k)}

/-- Only critical expectations enter this condition. The two
multipliers may differ, as may the majorizing constants. -/
def Jets (ν : State) (S : LatticeFamily) (p : RealTest) (T : ℕ → ℝ) (Q : FieldLaw 2)
    (X : Config 2 (k+k)) : Prop :=
  ∀ (u v : ℕ → ℕ), StrictMono u → StrictMono v →
    ∀ (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i),
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) Q →
    ∃ j l : ℕ → ℕ, StrictMono j ∧ StrictMono l ∧ ∀ M, ∃ a b,
      Expansion ν S p T (u ∘ j) (fun i => hu (j i)) M X a b ∧
      Expansion ν S p T (v ∘ l) (fun i => hv (l i)) M X a b

theorem refine_mesh (hu : Tendsto u atTop atTop) (hp' : ∀ i, 0 < u i)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hp' i))) Q) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ StrictMono (u ∘ j) ∧
      HasFieldLimit atTop (fun i =>
        law ν S (probeUnit ν S p) (reciprocal (u (j i)) (hp' (j i)))) Q := by
  obtain ⟨j,hj,hj'⟩ := strictMono_subseq_of_tendsto_atTop hu
  refine ⟨j,hj,hj',hc.1.comp hj.tendsto_atTop,fun n f => ?_⟩
  exact ⟨(hc.2 n f).1,fun i => (hc.2 n f).2.1 (j i),(hc.2 n f).2.2.comp hj.tendsto_atTop⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto T atTop atTop) (ha : OneArm ν) (hi : Function.Injective X)
    (hx : ∀ j, ‖X j‖ < 1)

include hν hS hp hT ha hi hx

theorem agreement (hq : 0 ≤ q) (h : HeatedLimit ν S p T q u Q P)
    (h' : HeatedLimit ν S p T q v Q R)
    (he : ∀ M, ∃ z : ℝ,
      Tendsto (fun i => compact ν S p T q M (u i) (h.pos i) X) atTop (𝓝 z) ∧
      Tendsto (fun i => compact ν S p T q M (v i) (h'.pos i) X) atTop (𝓝 z)) :
    cosine P (ends k) X = cosine R (ends k) X := by
  by_contra hn
  have hε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨M,hM,hM'⟩ := ((local_limit hν hS hp hT hq h ha hi hx (half_pos hε)).and
    (local_limit hν hS hp hT hq h' ha hi hx (half_pos hε))).exists
  obtain ⟨z,hz,hz'⟩ := he M
  have hl := le_of_tendsto (hz.sub_const (cosine P (ends k) X)).abs hM
  have hr := le_of_tendsto (hz'.sub_const (cosine R (ends k) X)).abs hM'
  rw [abs_sub_comm] at hl
  linarith only [hl,hr,abs_sub_le (cosine P (ends k) X) z (cosine R (ends k) X),hε]

theorem Jets.between (hj : Jets ν S p T Q X)
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (hu' : ∀ i, 0 < u i) (hv' : ∀ i, 0 < v i)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu' i))) Q)
    (hd : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv' i))) Q)
    (hd' : 0 ≤ d) (ht : d < t) :
    ∃ q ∈ Set.Ioo d t, ∃ (j l : ℕ → ℕ) (P R : FieldLaw 2),
      StrictMono j ∧ StrictMono l ∧ HeatedLimit ν S p T q (u ∘ j) Q P ∧
      HeatedLimit ν S p T q (v ∘ l) Q R ∧ cosine P (ends k) X = cosine R (ends k) X := by
  obtain ⟨i,hi',hui,hci⟩ := refine_mesh hu hu' hc
  obtain ⟨w,hw,hvw,hdw⟩ := refine_mesh hv hv' hd
  obtain ⟨a,b,hA,hB,he⟩ := hj (u ∘ i) (v ∘ w) hui hvw
    (fun n => hu' (i n)) (fun n => hv' (w n)) hci hdw
  obtain ⟨q,hq,hq'⟩ := (common_doses he).inter_open_nonempty _
    isOpen_Ioo (Set.nonempty_Ioo.mpr ht)
  have hq₀ := hd'.trans_lt hq.1
  obtain ⟨j,P,hj',h⟩ := joint_subseq hν hS hp hT hq₀ (hui.comp hA)
    (fun n => hu' (i (a n))) (by
      refine ⟨hci.1.comp hA.tendsto_atTop,fun n f => ?_⟩
      exact ⟨(hci.2 n f).1,fun _ => (hci.2 n f).2.1 _,(hci.2 n f).2.2.comp hA.tendsto_atTop⟩)
  obtain ⟨l,R,hl',h'⟩ := joint_subseq hν hS hp hT hq₀ (hvw.comp hB)
    (fun n => hv' (w (b n))) (by
      refine ⟨hdw.1.comp hB.tendsto_atTop,fun n f => ?_⟩
      exact ⟨(hdw.2 n f).1,fun _ => (hdw.2 n f).2.1 _,(hdw.2 n f).2.2.comp hB.tendsto_atTop⟩)
  refine ⟨q,hq,i ∘ a ∘ j,w ∘ b ∘ l,P,R,hi'.comp (hA.comp hj'),hw.comp (hB.comp hl'),h,h',
    agreement hν hS hp hT ha hi hx hq₀.le h h' ?_⟩
  intro M
  obtain ⟨z,hz,hz'⟩ := hq' M
  exact ⟨z,hz.comp hj'.tendsto_atTop,hz'.comp hl'.tendsto_atTop⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end

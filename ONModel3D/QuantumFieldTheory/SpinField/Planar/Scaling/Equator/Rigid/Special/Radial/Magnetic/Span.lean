module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Normalize
import Mathlib.Data.Finset.Max

/-! The projected words with strict heat gaps span the entire magnetic subspace in the physical representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Axis.Probe (Letter Traces)
open Planar.Recovery.Plane (space vacuum project vacuum_ae Realization)
open Planar.Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Annulus (move)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian.Charge.Truncation (clip clip_eq abs_clip abs_clip_le continuous_clip)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {n : ℕ} {T : Traces hm} {L : Fin n → Letter} {s : Fin n → ℝ} {u : space Q}

open Passage (Chain words)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : space Q →ₗᵢ[ℂ] H) {heat : ℝ → H →L[ℂ] H} {Ω : H}

def actor (T : Traces hm) (b : Letter) : H → H :=
  Function.extend J (J ∘ act T b) 0

theorem actor_apply (T : Traces hm) (b : Letter) (u : space Q) :
    actor J T b (J u) = J (act T b u) :=
  J.injective.extend_apply _ _ _

variable {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

local notation "P" => fun d : ℝ => translation hν hS ha hl (Pi.single 0 d)

variable (hJ : ∀ d : ℝ, 0 < d → ∀ x : space Q, J (translation hν hS ha hl (Pi.single 0 d) x) = heat d (J x))
    (hΩ : J (vacuum Q) = Ω) (hV : ∀ d, 0 < d → heat d Ω = Ω)

include hJ in
theorem actor_mem (T : Traces hm) (b : Letter) :
    ∀ w ∈ Set.range J, ∀ d > 0, actor J T b (heat d w) ∈ Set.range J := by
  rintro _ ⟨u,rfl⟩ d hd
  rw [← hJ d hd,actor_apply]
  exact Set.mem_range_self _

include hn hp hQ

private theorem first {L : Fin (n+1) → Letter} {s : Fin (n+1) → ℝ}
    (hu : Reads T L s u) (hs : ∀ i, 0 < s i) (hi : Function.Injective s) :
    ∃ (L' : Fin n → Letter) (s' : Fin n → ℝ) (v : space Q) (b : Letter) (d : ℝ),
      (∀ i, 0 < s' i) ∧ Function.Injective s' ∧ Reads T L' s' v ∧ 0 < d ∧
      u = P d (act T b v) := by
  obtain ⟨i,_,hi'⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  let t (j : Fin n) := s (i.succAbove j) - s i
  have ht (j) : 0 < t j := sub_pos.mpr (lt_of_le_of_ne (hi' _ (Finset.mem_univ _))
    (fun h => i.ne_succAbove j (hi h)))
  have ht' : Function.Injective t := fun _ _ h =>
    Fin.succAbove_right_inj.mp (hi (sub_left_inj.mp h))
  obtain ⟨v,hv⟩ := reads_exists hν hS hp hQ T (L ∘ i.succAbove) t
  refine ⟨_,_,v,L i,s i,ht,ht',hv,hs i,hu.unique ?_⟩
  have hp' := (Reads.prefix hν hS hp hQ hv (L i)).1
  have hn' : ∀ j, 0 ≤ (Fin.cons 0 t : Fin (n+1) → ℝ) j := by
    intro j
    cases j using Fin.cases with
    | zero => exact le_rfl
    | succ j => exact (ht j).le
  have hw := Reads.shift hν hS ha hl hn hp hQ hp' hn' (hs i)
  intro w
  rw [hw w]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  have hadd (x y : ℝ) : x + (y - x) = y := by rw [add_comm,sub_add_cancel]
  rw [Fin.prod_univ_succAbove (fun j => T.read (L j).color (L j).level (L j).point.2
    (move (Pi.single 0 (s j)) ω)) i,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,t,Function.comp_apply,add_zero,hadd]

include hJ hΩ hV

theorem word_of_reads (hu : Reads T L s u) (hs : ∀ i, 0 < s i) (hi : Function.Injective s) :
    ∃ d > 0, ∃ v, Chain heat (actor J T) Ω v ∧ heat d v = J u := by
  induction n generalizing u with
  | zero =>
    rw [hu.unique (reads_vacuum _ _ _),hΩ]
    exact ⟨1,one_pos,_,.nil,hV _ one_pos⟩
  | succ n ih =>
    obtain ⟨L',s',u',b,d,hs',hi',hu',hd,rfl⟩ := first hν hS ha hl hn hp hQ hu hs hi
    obtain ⟨e,he,v,hv,h⟩ := ih hu' hs' hi'
    refine ⟨d,hd,_,.cons b he hv,?_⟩
    rw [h,actor_apply,hJ _ hd]

theorem actor_words (T : Traces hm) :
    Set.range J ⊆ (words heat (actor J T) Ω).topologicalClosure := by
  let W := words heat (actor J T) Ω
  have hd : (Submodule.span ℂ {u | Positive T u}).topologicalClosure ≤
      W.topologicalClosure.comap J.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (W.isClosed_topologicalClosure.preimage J.continuous)
    rintro u ⟨n,L,s,hs,hi,hu⟩
    exact W.le_topologicalClosure (Submodule.subset_span
      (word_of_reads J hν hS ha hl hn hp hQ hJ hΩ hV hu hs hi))
  rw [positive_total hν hS hp hQ T hn] at hd
  rintro _ ⟨u,rfl⟩
  exact hd (Submodule.mem_top : u ∈ (⊤ : Submodule ℂ (space Q)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic

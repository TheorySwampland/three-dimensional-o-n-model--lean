module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each end of every dilation orbit has a subsequence converging
to a law realized at arbitrarily small heat readings. The energy
of other realizations of that law may have different limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Critical.Interaction Collision Filter NonGaussian Trace Orbit TopologicalSpace
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {t : Trace.Trial} {d : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : t.Sparse) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hs hQ

private theorem direction (hd : |d| = 1) (i : ℕ) :
    ∃ s : ℝ, (i : ℝ) ≤ d * s ∧ ∀ U ∈ 𝓝 (timeAct p s Q),
      ∃ᶠ j in atTop, sample ν S p j ∈ U ∧ (t.band j).heat < 1 / ((i:ℝ)+1) := by
  obtain ⟨B,hB⟩ := shift hν hS hp hs hQ (show (0:ℝ) < 1 / ((i:ℝ)+1) by positivity)
  obtain ⟨s,hb,hu⟩ := hB (d * (i+B))
  refine ⟨s,?_,hu⟩
  have hw : |d * (s - d * ((i:ℝ)+B))| ≤ B := by rw [abs_mul, hd, one_mul]; exact hb
  have he : d * d = 1 := by rw [← sq, ← sq_abs, hd, one_pow]
  rw [mul_sub, ← mul_assoc, he, one_mul] at hw
  linarith only [(abs_le.mp hw).1]

/-- At each of the two ends d = ±1, the limit is reached both
by translating Q and by an integer mesh of the original model. -/
theorem end_visit (hd : |d| = 1) :
    ∃ (P : FieldLaw 2) (s : ℕ → ℝ) (u : ℕ → ℕ),
      P ∈ clusterLaws ν S p ∧ Tendsto (fun i => d * s i) atTop atTop ∧
      Tendsto (fun i => timeAct p (s i) Q) atTop (𝓝 P) ∧
      Tendsto u atTop atTop ∧ Tendsto (sample ν S p ∘ u) atTop (𝓝 P) ∧
      Tendsto (fun i => (t.band (u i)).heat) atTop (𝓝 0) := by
  let K := clusterLaws ν S p
  have : MetrizableSpace ↥K := clusterLaws_metrizable hν hS hp
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp (clusterLaws_compact hν hS hp)
  choose s hg hnear using direction hν hS hp hs hQ hd
  let Y (i : ℕ) : K := ⟨timeAct p (s i) Q, timeAct_mem hν hS hp hQ _⟩
  obtain ⟨P,_,k,hk,hl⟩ := (isCompact_univ : IsCompact (Set.univ : Set ↥K)).tendsto_subseq
    (x := Y) (fun _ => Set.mem_univ _)
  have hY : Tendsto (fun i => timeAct p (s (k i)) Q) atTop (𝓝 P.val) :=
    tendsto_subtype_rng.mp hl
  have hsmall : Tendsto (fun i => (1:ℝ) / ((k i:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop
  obtain ⟨u,hu,hP,hheat⟩ := visit hν hS hp (t := t) (Q := P.val) (by
    intro U hU ε hε
    obtain ⟨V,hsub,hopen,hmem⟩ := mem_nhds_iff.mp hU
    obtain ⟨i,hi,hi'⟩ := ((hY.eventually_mem (hopen.mem_nhds hmem)).and
      (hsmall.eventually_lt_const hε)).exists
    exact (hnear (k i) V (hopen.mem_nhds hi)).mono fun _ h => ⟨hsub h.1,h.2.trans hi'⟩)
  have ht : Tendsto (fun i => d * s i) atTop atTop :=
    tendsto_atTop_mono hg tendsto_natCast_atTop_atTop
  exact ⟨P.val,s ∘ k,u,P.property,ht.comp hk.tendsto_atTop,hY,hu,hP,hheat⟩

theorem conformal_end (hw : t.Tests ν S p mesh) (hd : |d| = 1) :
    ∃ (P : FieldLaw 2) (s : ℕ → ℝ), P ∈ clusterLaws ν S p ∧
      Tendsto (fun i => d * s i) atTop atTop ∧
      Tendsto (fun i => timeAct p (s i) Q) atTop (𝓝 P) ∧
      Scales P (Law.dimension p P) ∧ Conformal (Magnetic.kernel P) (Law.dimension p P) := by
  obtain ⟨P,s,u,hP,ht,hl,hu,hv,he⟩ := end_visit hν hS hp hs hQ hd
  exact ⟨P,s,hP,ht,hl,(primary_on_mesh hν hS hp (a := mesh ∘ u) (vanishing.comp hu) hv
    (hw.vanishes hν hS hp vanishing hu he)).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

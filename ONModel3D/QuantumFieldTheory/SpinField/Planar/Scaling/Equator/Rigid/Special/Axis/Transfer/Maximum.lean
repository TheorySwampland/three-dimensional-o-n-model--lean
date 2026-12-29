module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Orbit

/-! The divergence response vanishes on the quiet set once its actual
axial spectrum and the primary law on each orbit are available. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter Set MeasureTheory Critical Collision NonGaussian Orbit
open Equator.Quiet (centres width centres_subset)
open Selection.Speed (spacing)
open Poisson (target)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {M : ℕ → ℝ → ℝ} {T w : ℕ → ℝ} {D : ℝ} {R : FieldLaw 2 → ℝ}

/-- The divergence spectrum reads the same response at every dilation.
Its real windows use the given physical network. -/
structure Divergence (R : FieldLaw 2 → ℝ) (p : RealTest) (Q : FieldLaw 2)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (N : ℝ → Network E) where
  spectrum : Measure ℝ
  vector : ℝ → (ℝ → ℝ) → E
  cap : ∃ C : ℝ, spectrum ≤ ENNReal.ofReal C • Spectral.weight 8
  reads : ∀ v, R (timeAct p v Q) = target 8 1 spectrum v
  windows : Windows spectrum N vector

universe u

/-- The divergence response of the law has a spectrum on some physical network. -/
def HasDivergence (R : FieldLaw 2 → ℝ) (p : RealTest) (Q : FieldLaw 2) : Prop :=
  ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (N : ℝ → Network E), Nonempty (Divergence R p Q N)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {N : ℝ → Network E}

local notation "F" => centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D)

/-- At a maximum on a dilation orbit, the divergence response is constant along that orbit. -/
theorem Divergence.constant_at_max {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (h : Divergence R p Q N)
    (hm : ∀ v, R (timeAct p v Q) ≤ R Q) (v : ℝ) :
    R (timeAct p v Q) = R Q := by
  obtain ⟨C,hC⟩ := h.cap
  have hzero : R Q = target 8 1 h.spectrum 0 := by
    simpa only [Orbit.timeAct_zero hν hS hp hQ] using h.reads 0
  have hmajor (s : ℝ) : target 8 1 h.spectrum s ≤ target 8 1 h.spectrum 0 := by
    rw [← h.reads s,← hzero]
    exact hm s
  have hconst := network_maximum (by norm_num : (0:ℝ) < 8) one_pos hC hmajor
    h.windows.gram h.windows.local_support h.windows.approximants
  exact (h.reads v).trans ((hconst v).trans hzero.symm)

/-- A primary limit on the maximizing orbit forces the response to vanish on every quiet centre. -/
theorem quiet_subset (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Equator.Quiet.Bounded M) (ht : Window.Transport M T w D)
    (hc : ContinuousOn R (clusterLaws ν S p))
    (hz : ∀ Q ∈ clusterLaws ν S p, 0 ≤ R Q ∧ (R Q = 0 ↔ Q ∈ primaryLaws ν S p))
    (ho : ∀ P ∈ F, ∃ Q ∈ primaryLaws ν S p, ∃ s : ℕ → ℝ,
      Tendsto (fun i => timeAct p (s i) P) atTop (𝓝 Q))
    (hd : ∀ P ∈ F, HasDivergence.{u} R p P) :
    F ⊆ primaryLaws ν S p := by
  intro P hP
  have hsub := centres_subset (probe_trajectory hν hS hp) (M := M) (T := T) (L := width D)
  have hcompact := Equator.Quiet.centres_compact hν hS hp hb ht (Equator.Quiet.room ht.nonneg)
  obtain ⟨B,hB,hmax⟩ := hcompact.exists_isMaxOn ⟨P,hP⟩ (hc.mono hsub)
  obtain ⟨_,_,_,_,_,⟨hW⟩⟩ := hd B hB
  have hquiet (v : ℝ) := Equator.Quiet.timeAct_mem hν hS hp ht hB v
  have hconst := hW.constant_at_max hν hS hp (hsub hB) (fun v => hmax (hquiet v))
  obtain ⟨Q,hQ,s,hs⟩ := ho B hB
  have hin : Tendsto (fun i => timeAct p (s i) B) atTop (𝓝[clusterLaws ν S p] Q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,.of_forall fun i => hsub (hquiet (s i))⟩
  have hlim := (hc Q hQ.1).tendsto.comp hin
  have hlim' : Tendsto (fun _ : ℕ => R B) atTop (𝓝 (R Q)) := by
    simpa only [Function.comp_def,hconst] using hlim
  have hzero := tendsto_nhds_unique hlim' tendsto_const_nhds
  rw [(hz Q hQ.1).2.mpr hQ] at hzero
  exact (hz P (hsub hP)).2.mp (le_antisymm ((hmax hP).trans_eq hzero.symm) (hz P (hsub hP)).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

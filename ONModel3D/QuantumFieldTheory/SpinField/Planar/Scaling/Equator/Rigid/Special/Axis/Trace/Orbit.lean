module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Maximum

/-! A single physical realization at an axial support point gives
a conformal fixed law in the original dilation orbit closure. On
quiet windows the supporting point may itself be chosen quiet. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter Set Critical Critical.Interaction Collision NonGaussian Orbit
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open Equator.Quiet (centres width centres_subset)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}

/-- The physical chart is required on one mesh realizing the field law. -/
def SurfaceLaw (hν : IsFreeBoundaryState betaChi ν)
    (S : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) : Prop :=
  ∃ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (U : Ultrafilter ℕ)
      (W : Ultrafilter (ℕ × ℕ)) (hu : (U : Filter ℕ) ≤ atTop)
      (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (g : Grid hν hW (ht.mono_left hu)),
    Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q) ∧
    Nonempty (Kinematics g.surface) ∧ DiskLaw g.surface ∧ Rays g.surface

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem SurfaceLaw.primary (h : SurfaceLaw hν S p Q)
    {q : ℝ} (hlo : 1 < q) (hhi : q < 3/2) (hy : 0 < line Q 1)
    (hd : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    Q ∈ primaryLaws ν S p := by
  obtain ⟨t,ht,U,W,hu,hW,g,hl,⟨K⟩,hD,hY⟩ := h
  exact (Grid.primary hν hS hu hW ht hl g K hD hY hp hlo hhi hy hd).2.2.2.2

theorem primary_in_closure (hP : P ∈ clusterLaws ν S p)
    (hg : ∀ Q ∈ closure (range fun s => timeAct p s P), Q ∈ clusterLaws ν S p →
      ∀ q : ℝ, 1 < q → q < 3/2 → 0 < line Q 1 →
        (∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) → SurfaceLaw hν S p Q) :
    ∃ Q ∈ primaryLaws ν S p, ∃ s : ℕ → ℝ, Tendsto (fun i => timeAct p (s i) P) atTop (𝓝 Q) := by
  obtain ⟨Q,hQ,s,q,hs,hlo,hhi,hy,hd⟩ := Axis.support hν hS hp hP
  have hc := mem_closure_of_tendsto hs (.of_forall fun i =>
    show timeAct p (s i) P ∈ range (fun t => timeAct p t P) from ⟨s i,rfl⟩)
  have h := hg Q hc hQ q hlo hhi hy hd
  exact ⟨Q,h.primary hν hS hp hlo hhi hy hd,s,hs⟩

variable {M : ℕ → ℝ → ℝ} {T w : ℕ → ℝ} {D : ℝ} {R : FieldLaw 2 → ℝ}
    {E : FieldLaw 2 → Type*} [∀ Q, NormedAddCommGroup (E Q)]
    [∀ Q, InnerProductSpace ℂ (E Q)] [∀ Q, CompleteSpace (E Q)]
    {N : ∀ Q, ℝ → Network (E Q)}

local notation "F" => centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D)

theorem quiet_primary (hb : Equator.Quiet.Bounded M) (ht : Window.Transport M T w D)
    (hg : ∀ Q ∈ F, ∀ q : ℝ, 1 < q → q < 3/2 → 0 < line Q 1 →
      (∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) → SurfaceLaw hν S p Q)
    (hc : ContinuousOn R (clusterLaws ν S p))
    (hz : ∀ Q ∈ clusterLaws ν S p, 0 ≤ R Q ∧ (R Q = 0 ↔ Q ∈ primaryLaws ν S p))
    (hd : ∀ P ∈ F, Nonempty (Transfer.Divergence R p P (N P))) :
    F ⊆ primaryLaws ν S p := by
  refine Transfer.quiet_subset hν hS hp hb ht hc hz ?_ hd
  intro P hP
  refine primary_in_closure hν hS hp (centres_subset (probe_trajectory hν hS hp) hP) ?_
  intro Q hQ _
  exact hg Q (Equator.Quiet.orbit_subset hν hS hp hb ht hP hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

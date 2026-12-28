module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Bounds

/-! Critical preparations with the lattice, localization and exterior
limits in that order. The only singularity test is on the restrictions
of the magnetic fields to individual physical annuli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Critical Filter MeasureTheory NonGaussian
open Delete.Exterior (limits)
open Uniqueness (Realizes)
open Wall.Separation (Annulus Window)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hS : IsRawField S} {p : RealTest} {Q : FieldLaw 2}
    {ι κ : Type} {l : Filter ι} {m : Filter κ}
    {u : ℕ → ℕ} {j : ι → ℕ} {P : ι → Wall.Pair} {k : ℕ} {A C d : ℝ}

/-- A single real vector test in the given probe unit is enough.
Different annuli can have different limiting field laws. -/
def Magnetic (l : Filter ι) (j : ι → ℕ) (P : ι → Wall.Pair)
    (h : Realizes ν S p u Q) : Prop :=
  ∀ t > (0 : ℝ), ∃ M : FieldLaw 2,
    (Q.toMeasure.map (Annulus.read t)).MutuallySingular (M.toMeasure.map (Annulus.read t)) ∧
      ∀ g : Annulus t, Tendsto
        (fun i => ∫ σ, (P i).source σ • Window.exponential g.val (Window.normalized h (j i) σ)
          ∂Wall.vacuum) l (𝓝 (∫ ω, Window.exponential g.val ω ∂M.toMeasure))

variable {h : Realizes ν S p u Q}

theorem Magnetic.marks (hm : Magnetic l j P h) (hn : Tendsto j l atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Current.BoundedTwist) (hd : 0 < d) (ha : SourceBounds l (u ∘ j) P d A)
    (he : ∀ᶠ i in l, Detection.Mixing.error (P i) ≤ 1/8)
    {α D : ℝ} (hα : d < α) (hg : Detection.Decay l (u ∘ j) P α d D) :
    Marks l (u ∘ j) P d A := by
  have hs : ∀ t > (0 : ℝ), ∃ I : Type,
      Nonempty (Wall.Separation.Phase l t (u ∘ j) P I) := by
    intro t ht'
    obtain ⟨M,hs,hc⟩ := hm t ht'
    exact Annulus.separated h hν hS hp ht' hn hs hc
  have hu := h.strict.tendsto_atTop.comp hn
  obtain ⟨_,⟨H⟩⟩ := hs 1 one_pos
  exact ⟨ha,ha.mean ht hd hu,hs,he,hg.mixing ht (hd.trans hα).le hα ha hu H.normalize⟩

private theorem limits_neBot [l.NeBot] [m.NeBot] : (limits l m).NeBot := by
  constructor
  intro he
  have hx : ∀ᶠ _ in limits l m, False := by simp [he]
  rw [Delete.Exterior.limits,eventually_curry_iff] at hx
  obtain ⟨_,hy⟩ := hx.exists
  rw [eventually_curry_iff] at hy
  obtain ⟨_,hz⟩ := hy.exists
  exact hz.exists.choose_spec

/-- All preparations are tested against one realization of the
critical law. At each fixed exterior distance the lattice limit
precedes removing the point width. -/
structure Sources (l : Filter ι) (m : Filter κ) (j : ι → ℕ)
    (h : Realizes ν S p u Q) (P : ℝ × κ × ι → Wall.Pair) (d : ℝ) : Prop where
  diverges : Tendsto j l atTop
  magnetic : Magnetic (limits l m) (fun z => j z.2.2) P h
  rotation : ∀ᶠ z in limits l m, Detection.Mixing.error (P z) ≤ 1/8
  inside : Delete.Exterior.Near (limits l m) (fun z => u (j z.2.2)) P d
  outside : Delete.Exterior.Far (limits l m) (fun z => u (j z.2.2)) P
  exterior : ∃ V D L, Delete.Exterior.Represents l m V d P ∧
    Delete.Exterior.Decay l m (u ∘ j) V d D L
  gap : ∃ α D, d < α ∧
    Detection.Decay (limits l m) (fun z => u (j z.2.2)) P α d D

theorem Sources.wall [l.NeBot] [m.NeBot] {Y : ℝ × κ × ι → Wall.Pair}
    (hs : Sources l m j h Y d)
    (hb : Bond.Recovers ν hS p) (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (ht : Current.BoundedTwist) (hC : 0 < C) (hflow : Dose.Transport.Flow ν k C)
    (hd : 0 < d) (hu : d ≤ 3) : WallTest (Unit.T ν) u d := by
  let := limits_neBot (l := l) (m := m)
  have hj : Tendsto (fun z : ℝ × κ × ι => j z.2.2) (limits l m) atTop :=
    Delete.Exterior.lift hs.diverges
  obtain ⟨V,D,L,hy,hv⟩ := hs.exterior
  obtain ⟨_,ha⟩ := hv.sourceBounds ht (h.strict.tendsto_atTop.comp hs.diverges)
    hy hs.inside hs.outside
  obtain ⟨_,_,hα,hg⟩ := hs.gap
  have hm := hs.magnetic.marks hj hν hS hp ht hd ha hs.rotation hα hg
  exact hm.wall hb hν hp ht hC hflow h.strict.tendsto_atTop hj hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

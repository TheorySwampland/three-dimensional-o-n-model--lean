module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

/-! For a fixed configuration we may choose the windows, the
position of the one-bond insertion and the comparison word anew at
every entry of the derivative test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Critical Heat Filter NonGaussian Set
open Reheat (profile)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {Δ e κ : ℝ}

def Tests (he : Insertion h E) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (κ : ℝ) : Prop :=
  ∀ N : ℕ, ∀ δ > (0:ℝ), ∃ (j : ℕ) (b : ℝ), 1 ≤ j ∧ 0 < b ∧
    ∀ᶠ s : ℝ in atTop, ∀ hs : Far N s, ∀ x : Table N s, 0 < x.n →
      (∀ i, ‖x.x i‖ ≤ N+2) → Apart x.x s b →
      ∃ i : Fin (2*x.n),
        let B := s ^ (min δ 1)
        let mark := observe he hf hν hS hp hr hd ht hz hg hs x
        Path (Realized mark (localClass P κ j s) s B)
          (Terminal.unmarkedPath x P i) (Terminal.markedPath x P i)
          (s ^ (-b)) B (s ^ (-(11:ℝ)))

variable {he : Insertion h E} {hf : Consistent ν S p Q}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hb : Bond.Recovers ν hS p} {hd : Bond.Detected Q Δ e} {ht : 0 < t}
    {hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0)}
    {hg : Relative (profile P)}

theorem Tests.terminal (hw : Tests he hf hν hS hp hb hd ht hz hg κ) :
    Terminal.Tests he hf hν hS hp hb hd ht hz hg κ := by
  intro N δ hδ
  obtain ⟨j,b,hj,hb',hh⟩ := hw N δ hδ
  refine ⟨j,b,hb',?_⟩
  filter_upwards [eventually_ge_atTop 1,hh] with s hs hm hs' x hn hx hsep
  have hs₀ := hs'.positive
  obtain ⟨i,hpath⟩ := hm hs' x hn hx hsep
  obtain ⟨L,⟨z,w,hw',hl⟩,hL⟩ := choose (B := s ^ (min δ 1)) (ε := s ^ (-(11:ℝ))/4)
    he hf hν hS hp hb hd ht hz hg hs' x hs (by positivity) hj (by positivity) κ
  obtain ⟨M,hM⟩ := hpath.derivative hL
  exact ⟨i,z.val,z.property,w,hw',L,M,hl,hM⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

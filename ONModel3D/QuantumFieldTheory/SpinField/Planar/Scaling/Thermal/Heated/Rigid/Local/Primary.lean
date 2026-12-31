module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Primary.Pole

/-! At a maximal level-weighted leg, a nonzero normalized reading
contradicts the primary-band spin test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Sequence

open Critical Filter MeasureTheory Stress StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Weak (level)
open Truncate (Strong)
open scoped Topology

variable {ν : Collision.State} {s : Sequence ν} {K : ℕ} {C δ : ℝ}
    {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

private theorem Primary.Run.impossible (d : Primary.Run s K C δ)
    (b : Insertion.Base ν S hS p) (hs : s.Bounds) (hδ : 0 < δ) : False := by
  obtain ⟨e,Q,m,hu,hβ⟩ := d.tangent b
  obtain ⟨Δ,a,μ,r,⟨D⟩⟩ := Axial.data m 0
  have hg := e.growth hδ
  have hm : Tendsto (fun i => (e.width i:ℝ)*Thermal.m (m.β i)) atTop (𝓝 0) := by
    rw [hβ]
    exact e.mass hs
  rw [← hβ] at hg
  have hc := hg.control r hu hm
  rw [add_zero] at hc
  have hr : ∀ᶠ i in atTop, Axial.RealPart (e.read i) := by
    filter_upwards [e.fits hδ 1] with i hi
    exact ((e.pick i).comparison le_rfl hi).real
  have hp := Axial.at_pole hu (z := fun i => 32*e.width i)
    (fun _ => ⟨le_rfl,Nat.le_succ _⟩) 0
  have hq := D.primary (hc.cost hu) hr hp (e.negligible hs r hu hβ)
  have hh := hq.strong hu hc e.grows hm (by linarith only [r.upper])
    (by norm_num : (0:ℝ) < 1/2)
  rw [hβ] at hh
  obtain ⟨i,hi⟩ := hh.exists
  exact (e.pick i).sharp hi

theorem primary (b : Insertion.Base ν S hS p) (hs : s.Bounds)
    (K : ℕ) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D > (0:ℝ), ∃ M : ℕ, ∀ᶠ i in atTop, ∀ A : ℕ, δ*s.n i ≤ A → Window s i K A C →
      ∀ z ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), 256*(A:ℝ) ≤ ‖y-z‖ →
      ∀ g : Flip, ∀ j : ℕ, M ≤ j → j ≤ A →
        Strong (s.β i) 128 (s.baseLeg i z y g) (4*j) (D*s.L i^2/level (s.β i) (4*j)) := by
  by_contra h
  have hp (n : ℕ) : Nonempty (Primary.Peak s K C δ n) :=
    Primary.peak fun he => h ⟨(n:ℝ)+1,by positivity,n+1,he⟩
  let d : Primary.Run s K C δ := ⟨id,tendsto_id,fun n => Classical.choice (hp n)⟩
  exact d.impossible b hs hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Sequence
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Annulus

/-! Dipole transfer from the actual single-bond insertion. Only a
separated local word requires a trial. The outer pair in that trial
is the same pair that occurs in the measured covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Critical Heat Filter NonGaussian
open Reheat (profile)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {Δ e κ : ℝ}

/-- The angular and derivative tests at a fixed high order. They
are only used on configurations in the indicated ball with a
polynomial lower bound on the distances of the inner legs. -/
def SeparatedTrials (he : Insertion h E) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (κ : ℝ) : Prop :=
  ∀ N : ℕ, ∀ δ > (0:ℝ), ∃ (j : ℕ) (a : ℝ), 0 < a ∧
    ∀ᶠ s : ℝ in atTop, ∀ hs : Far N s,
      ∀ x : Table N s, (∀ i, ‖x.x i‖ ≤ N+2) → Apart x.x s a →
      ∃ z : QFTInfra.Foundation.Point 2, ∃ hz' : ‖z‖ ≤ N+3, ∃ w ∈ localClass P κ j s, ∃ L,
        let hT := hr.tendsto_T hν hp
        let d := (x.sensor he hs z hz').data hf hν hS hp hT hr hd ht hz
        Nonempty (Trial (d.marking hν hS hp hT ht hg) s (s ^ (min δ 1)) w L) ∧
        Nonempty (Contraction (x.value P κ) L (s ^ (min δ 1)) (s ^ (-(11:ℝ))))

theorem transfer (he : Insertion h E) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hκ : 0 ≤ κ) (hΔ : Δ ≤ κ)
    (hc : ∀ N : ℕ, ∃ M, Insertion.Sections E (margin N) (N+1) M)
    (hw : Short P Δ κ) (htest : SeparatedTrials he hf hν hS hp hr hd ht hz hg κ) :
    DipoleTests h hν hS hp (hr.tendsto_T hν hp) ht hg κ := by
  refine he.tests hf hν hS hp (hr.tendsto_T hν hp) hr hd ht hz hg ?_
  intro N δ hδ
  obtain ⟨M,hM⟩ := hc N
  obtain ⟨j,a,ha,hy⟩ := htest N δ hδ
  obtain ⟨α,K,hα,hK,hu⟩ := hw.uniform hκ hΔ N ha
  refine ⟨j,margin N,N+1,M,α,depth N,K,by positivity,hM,hα,hK,?_⟩
  filter_upwards [hu,hy,eventually_far N] with s hs hsep hs'
  refine ⟨_,_,_,_,hs.1,hs.2.1,fun x hx => ?_⟩
  obtain ⟨z,hz',hw'⟩ := hsep hs' x.val (hs.2.2 x) hx
  exact ⟨_,x.val.sensor_mem he hs' z hz',hw'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

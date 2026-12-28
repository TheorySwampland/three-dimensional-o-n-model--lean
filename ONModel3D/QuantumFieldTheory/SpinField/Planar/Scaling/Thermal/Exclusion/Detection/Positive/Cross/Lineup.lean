module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Contest

/-! Keep the prescribed pair at the target charge. All other charges
are prepared directly at the fixed distance of that pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology
open Selection.Threshold (Fiber)
open Wall (Pair)
open Wall.Separation
open Axial (far)
open Delete

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
  {C : ℕ → Frame P l} {m : ℕ} {t : ℝ} {k : Γ}
  {g : {a : Γ // a ≠ 0} → P.Charge}
  {J : {a : Γ // a ≠ 0} → Family N Axial.width}
  {U : ℕ × ι → Pair} {Q : ℝ × ℕ × ι → Pair}

def lineup (P : Fiber) (g : {a : Γ // a ≠ 0} → P.Charge)
    (J : {a : Γ // a ≠ 0} → Family N Axial.width)
    (m : ℕ) (k : Γ) (U : ℕ × ι → Pair) (z : ℕ × ι) (a : Γ) : Pair :=
  if a = k then U z
  else if ha : a ≠ 0 then sparse (P.bottom (g ⟨a,ha⟩)) (J ⟨a,ha⟩) m z
  else trivialPair

theorem target : (fun z => lineup P g J m k U z k) = U := by
  funext z
  simp [lineup]

theorem restrict {α : Type*} {w w' : Filter α} {G : α → Γ → Pair} {A : α → Finset Site}
    (h : Patch.Contest w G k A) (hw : w' ≤ w) : Patch.Contest w' G k A :=
  ⟨h.unit,fun a => (h.support a).filter_mono hw,
    fun a ha => ⟨((h.mean a ha).1).mono_left hw,((h.mean a ha).2).mono_left hw⟩,
    fun a ha he => ⟨Tendsto.mono_left (h.mixed a ha he).1 hw,Tendsto.mono_left (h.mixed a ha he).2 hw⟩⟩

theorem contest_at (hn : Tendsto N l atTop) (ht : 0 < t) (hy : 2*t < far m)
    (hk : k ≠ 0) (hg : Injective g)
    (hp : ∀ c, Prepared C (g c) (J c))
    (hr : Readout l N (P.bottom (g ⟨k,hk⟩)) (J ⟨k,hk⟩) m U) :
    Patch.Contest (atTop.curry l) (lineup P g J m k U) k (fun z => box ⌊t * N z.2⌋₊) := by
  refine contest hn ht hy hk hg hp ?_ ?_
  · intro z
    rw [show lineup P g J m k U z 0 = trivialPair by simp [lineup,hk.symm]]
    exact ⟨rfl,rfl⟩
  · rintro ⟨a,ha⟩
    by_cases he : a = k
    · subst a
      rw [target]
      exact hr
    simpa only [lineup,ite_eq_right he,dite_eq_left ha] using
      sparse_readout hn (P.bottom (g ⟨a,ha⟩)) (J ⟨a,ha⟩) m

theorem competition (hn : Tendsto N l atTop) (ht : 0 < t) (hk : k ≠ 0) (hg : Injective g)
    (hp : ∀ c, Prepared C (g c) (J c))
    (hx : Represents l atTop Axial.width (P.bottom (g ⟨k,hk⟩)) (sample (J ⟨k,hk⟩)) Q)
    (hy : Exterior.Represents l atTop
      (Axial.shifted N (J ⟨k,hk⟩) (P.bottom (g ⟨k,hk⟩))) (P.bottom (g ⟨k,hk⟩)) Q) :
    ∀ᶠ m in atTop, ∀ w : Filter (ℕ × ι), w ≤ atTop.curry l →
      Patch.Contest w (lineup P g J m k (fun z => Q (far m,z))) k
        (fun z => box ⌊t * N z.2⌋₊) := by
  filter_upwards [readout hx hy,Axial.far_limit.eventually_gt_atTop (2*t)] with m hm hm' w hw
  exact restrict (contest_at hn ht hm' hk hg hp hm) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end

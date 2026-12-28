module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Independent representatives for successive column differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)


/-- The cost may use any representative of the divergence.
Representatives for consecutive differences need not be compatible. -/
def Lift (ν : Collision.State) (d : ℕ) (F : Observable) (b : ℝ) : Prop :=
  ∃ U : Column, Ready U ∧ divergence U = F ∧ energy ν d U ≤ b

variable {a b : ℝ}

theorem Lift.add (h : Lift ν d X a) (g : Lift ν d Y b)
    (hν : IsFreeBoundaryState betaChi ν) : Lift ν d (X+Y) (2*a + 2*b) := by
  obtain ⟨U,hu,rfl,ha⟩ := h
  obtain ⟨V,hv,rfl,hb⟩ := g
  exact ⟨_,hu.add hv,divergence_add ..,(energy_add hν hu hv d).trans
    (by linarith only [ha,hb])⟩

theorem Lift.later (h : Lift ν d X a) (hν : IsFreeBoundaryState betaChi ν) (hk : d ≤ k) :
    Lift ν k X a := by
  obtain ⟨U,hu,rfl,ha⟩ := h
  exact ⟨_,hu,rfl,(energy_anti hν hu hk).trans ha⟩

theorem Lift.of_update (hν : IsFreeBoundaryState betaChi ν) {Λ : Finset Site}
    (hΛ : Interior Λ (gap d)) {V : Column} (hv : Ready V)
    (he : divergence V = X) (hp : price ν Λ V ≤ a) : Lift ν d X a :=
  ⟨V,hv,he,(energy_le hν hΛ hv).trans hp⟩

def Stable (ν : Collision.State) (F : ℕ → Observable) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop,
    Lift ν (2*d) (F (2*d) - F d) ε

theorem Stable.multiple {F : ℕ → Observable} (h : Stable ν F)
    (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, Lift ν (2^i*d) (F (2^i*d) - F d) ε := by
  induction i generalizing ε with
  | zero =>
    filter_upwards with d
    rw [pow_zero,one_mul,sub_self]
    refine ⟨0,fun _ => Localized.zero,?_,?_⟩
    · have he := divergence_smul 0 (0 : Column)
      simpa only [zero_smul] using he
    simpa [energy,size_zero] using hε.le
  | succ i ih =>
    have hp : Tendsto (fun d : ℕ => 2^i*d) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by positivity)) tendsto_id
    have hs : 0 < ε/4 := by positivity
    filter_upwards [ih hs,hp.eventually (h _ hs)] with d hd he
    have hg := he.add (hd.later hν (show 2^i*d ≤ 2*(2^i*d) by omega)) hν
    rw [sub_add_sub_cancel,show 2*(ε/4)+2*(ε/4) = ε by ring] at hg
    rw [pow_succ',mul_assoc]
    exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Weight

/-! Centered readings of lattice spins or pendants at the time of a visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Moderate.Variance (Tame)

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (j : Fin R)

def prediction (e : T → Vertex T) (f : Spin N → ℝ) : Table T R N := fun i ω σ =>
  look hab H (fun τ => f (τ (e i))) (pre hab H P ω (P.atSite j i) σ) σ

def deviation (e : T → Vertex T) (f : Spin N → ℝ) : Table T R N := fun i ω σ =>
  prediction hab H P j e f i ω σ - mean H (fun τ => f (τ (e i)))

def Input (B : ℝ) : Prop :=
  ∀ w : Table T R N, Weight hab H P j w → ∀ f ∈ Record.readings hab,
    avg H P (fun i ω σ => w i ω σ * deviation hab H P j Sum.inl f i ω σ ^ 2) ≤
      B * Real.sqrt (avg H P w)

theorem tame_prediction (hH : Continuous H) (e : T → Vertex T)
    {f : Spin N → ℝ} (hf : Continuous f) (i : T) (ω : Tape T R) :
    Tame (prediction hab H P j e f i ω) := by
  have hg : Continuous (fun τ : Vertex T → Spin N => f (τ (e i))) :=
    hf.comp (continuous_apply _)
  obtain ⟨B, hB⟩ := Record.exists_bound hg
  exact ⟨Record.measurable_adapted_look hab hH hg (levels_pre hab H P ω _ hH),
    B, fun σ => Record.abs_look_le hab hH hg hB σ⟩

theorem tame_deviation (hH : Continuous H) (e : T → Vertex T)
    {f : Spin N → ℝ} (hf : Continuous f) (i : T) (ω : Tape T R) :
    Tame (deviation hab H P j e f i ω) := by
  unfold deviation
  simpa only [sub_eq_add_neg] using
    (tame_prediction hab H P j hH e hf i ω).add
      (Variance.tame_const (-mean H (fun τ => f (τ (e i)))))

theorem unread {i : T} {ω : Tape T R} {σ : Vertex T → Spin N}
    (he : enter hab H P ω σ (P.atSite j i)) :
    Sum.inr i ∉ pre hab H P ω (P.atSite j i) σ := by
  intro h
  obtain ⟨l, hl, hi, hv⟩ := (mem_read hab H P ω σ _ _).mp h
  exact he l hl (by simpa using (Sum.inr_injective hi).symm) hv.1

theorem of_estimate {N : ℕ+} {a b : Fin N} {hab : a ≠ b} {β C u s h v : ℝ} {k R : ℕ}
    (hI : Estimate hab β C) (hw : Pressure.Window β a b k u s h)
    (hv : 0 < v) (hv' : v ≤ 1) (hr : Record.ripple N k h ≤ v) (hs : (s + h) ^ 2 ≤ Real.sqrt v)
    {P : Plan (DyadicTorus k) R} (hP : P.Valid) {j : Fin R}
    (hi : intensity hab (dyadicAction β a b k s h) P j ≤ v) :
    Input hab (dyadicAction β a b k s h) P j (C * (1 + Real.log v ^ 2) * Real.sqrt v) := by
  intro w hw' f hf
  have he := hI hw.plane hw.sle hw.hpos hw.upper hv hv' hr hs P hP j hi w hw' f hf
  have h0 (i : DyadicTorus k) := Record.integral_lattice (β := β) (a := a) (b := b)
    (s := s) (h := h) (G := fun η => f (η i)) ((Record.continuous_reading hab hf).comp
      (continuous_apply i))
  simp_rw [h0] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end

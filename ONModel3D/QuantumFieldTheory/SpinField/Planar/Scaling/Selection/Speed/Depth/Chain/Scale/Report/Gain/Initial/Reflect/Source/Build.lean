module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Source.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The history of the large cube supplies the exceptional ring for the common signed statistic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Source

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Real (log exp sqrt)
open Trace (close_to_zero log_large)
open Shape (Physics Request Stock allowance cutoff extra)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {B J m ℓ r n R a b : ℕ} {C c d y u ε : ℝ} {p q : Letters A}
    {f g : ∀ t, Word A t → ℝ} {P : Physics} {s : Request P B y u ε} {r₀ : ℕ}
    {β : Group3 →* Equiv.Perm A} {t t' : Meter} {x : Layer A}

open Carrier.Feedback (summed Modulo)
open Meet.Reading (record)
open Carrier.Spin (carryWord)

/-- A coarse covering history with the corresponding local second moments. -/
def History (p q : Letters A) (C : ℝ) (J : ℕ) (d : ℝ) : Prop :=
  ∃ (p' q' : ℕ → Letters A) (K j k : ℕ) (N : ℝ),
    p' 0 = p ∧ q' 0 = q ∧ N ≤ C*(1-log d)^J*d^(-(1/10:ℝ)) ∧
    Cover p' q' j K (record (p' 0) (q' 0) (box (8*Shape.radius d))) N (d^6) 0 0 k ∧
    ∀ i ≤ K, (record (p' i) (q' i) (box j)).moment 2 ≤ C*(1-log d)^J*d^2

theorem screen (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (hC : 0 ≤ C) (J : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {p q : Letters A} {m B : ℕ} {β : Group3 →* Equiv.Perm A}
      (u : Common β p q m B d), History p q C J d →
      (∀ V z, 0 < entries p V z) → (∀ V z, 0 < entries q V z) →
      ((box (4*Shape.radius d)).card:ℝ) ≤ C*d^(-(1/10:ℝ)) →
      trunc d ≤ m → 2*m ≤ Shape.radius d →
      ∃ O N : Set (Word A (8*Shape.radius d)), Screen p q u.T (cutoff B d) (sqrt d)
        (d^(1/40:ℝ)) (2*Shape.radius d) (4*Shape.radius d) O N ∧
      both p q (box (8*Shape.radius d)) O ≤ d^(1/5:ℝ) ∧
      both p q (box (8*Shape.radius d)) N ≤ d^allowance B := by
  obtain ⟨δ,hδ,_,hh⟩ := bulk_screen C J hC
  filter_upwards [close_to_zero hδ] with d hd p q m B β u h hp hq hV ht hM
  obtain ⟨p',q',K,j,k,N,h₀,h₁,hN,hcov,hm⟩ := h
  subst p q
  have hr : 2*Shape.radius d + 2*m + 2*trunc d ≤ 4*Shape.radius d := by omega
  have hn : 4*Shape.radius d + m ≤ 8*Shape.radius d := by omega
  obtain ⟨η,E,he,hη,hE⟩ := u.signed _ _ _ hr hn le_rfl 4 (by norm_num) le_rfl
  have hf (i : Site) (hi : i ∈ box (4*Shape.radius d)) :
      both (p' 0) (q' 0) (box (8*Shape.radius d))
        (fault (p' 0) (q' 0) u.T (cutoff B d) (sqrt d) i) ≤ 2*d^(3/8:ℝ) := by
    rw [two_mul]
    exact add_le_add (u.rare.fault_cost hi hn) (u.rare'.fault_cost hi hn)
  obtain ⟨O,N',hs,hO,hN'⟩ := hh _ hd.1 hd.2.le hp hq hV hN hcov hm he hη hf
  exact ⟨O,N',hs,hO,hN'.trans hE⟩

theorem build (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (s : Request P B y u ε) (hC : P.cost ≤ C) (J : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {r₀ m : ℕ} {β : Group3 →* Equiv.Perm A} {x : Layer A}
      {z : Shape.Grid s.K s.n} (h : Stock A s r₀ d),
      Shape.Ground z P.gain y u s.c d m → trunc d ≤ m → Input h.params β x →
      History x.p x.q C J d → Nonempty (Common β x.p x.q m B d) →
      ∃ F : Frame h.params β x m (2*Shape.radius d) (8*Shape.radius d) (cutoff B d),
        F.SignedRing ⌊d^(-y)⌋₊ (⌊d^(-y)⌋₊ + 2*⌊d^(-u)⌋₊) (⌊d^(-y)⌋₊ + 4*⌊d^(-u)⌋₊) := by
  filter_upwards [screen A (P.nonneg.trans hC) J] with d hs r₀ m β x z h hg ht hi hc hw
  obtain ⟨w⟩ := hw
  have hv := h.volume.trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg h.rates.pos.le _))
  have ha := hg.first
  have hb := hg.second
  have hm := hg.gap
  obtain ⟨O,N,hbase,hO,hN⟩ := hs w hc hi.pos hi.pos' hv ht (by omega)
  let F : Frame h.params β x m (2*Shape.radius d) (8*Shape.radius d) (cutoff B d) :=
    ⟨hi,w.T,O,N,w.fixed,w.rare,w.rare',hbase,hO,hN⟩
  refine ⟨F,?_⟩
  obtain ⟨η,E,he,hη,hE⟩ := w.signed ⌊d^(-y)⌋₊ (⌊d^(-y)⌋₊ + 2*⌊d^(-u)⌋₊)
    (⌊d^(-y)⌋₊ + 4*⌊d^(-u)⌋₊) (by omega) (by omega) (by omega) 2 (by norm_num) (by norm_num)
  have hE' : E ≤ d^allowance B := by
    linarith only [hE,Real.rpow_nonneg h.rates.pos.le (allowance B)]
  exact ⟨η,E,he,hη,hE'⟩

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

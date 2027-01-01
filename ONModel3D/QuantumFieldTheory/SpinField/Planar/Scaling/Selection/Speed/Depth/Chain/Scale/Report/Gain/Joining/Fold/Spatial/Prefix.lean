module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Column
import Mathlib.Tactic.GCongr

/-! Pass from all lower-degree approximants on an inner cube to every degree
up to the next cutoff on the chosen larger cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

variable {d t : ℕ} {hn : n ≤ m} {hm : m ≤ N}
    {u : ℕ → Letters A} {G : ℕ → ℕ → Test A N} {W : ℕ → ℕ → Rule A}

def Recurs (G : ℕ → ℕ → Test A N) (W : ℕ → ℕ → Rule A) (t : ℕ) : Prop :=
  ∀ i < t, ∀ d, G (i+1) d = ∑ j ∈ range (d+1), W i (d-j) N N ⟨le_rfl⟩ (G i j)

def Prefix (u : ℕ → Letters A) (G : ℕ → ℕ → Test A N) (hm : m ≤ N)
    (t k r : ℕ) (H E : ℝ) : Prop :=
  ∀ i ≤ t, ∀ d < k, Approx (u i) hm (2*r) r H (E*H) (G i d)

set_option maxHeartbeats 800000 in
theorem prefix_succ {S : ℕ} (hH : 0 ≤ H) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hr : 0 < r) (ht : t ≤ N) (hSR : R ≤ S)
    (h₀ : ∀ d ≤ k, Approx (u 0) hm (2*r) r H 0 (G 0 d))
    (hG : Recurs G W t)
    (h0 : ∀ i < t, Move (W i 0) (u i) (u (i+1)) (le_refl m) hm (2*r) r (2*r) r 1 (B*E))
    (hp : ∀ i < t, ∀ l ≤ k, Move (W i l) (u i) (u (i+1)) hn hm R R (2*r) r B (B*E))
    (hl : Prefix u G (hn.trans hm) t k S H E) :
    Prefix u G hm t (k+1) r (factor N k B*H) E := by
  intro i hi d hd
  have hdk := Nat.le_of_lt_succ hd
  have h := column (G := G) (d := d) (R := R) (r := r) (u := u) (W := W) (hn := hn) (hm := hm)
    hH hB hE hr (hi.trans ht) (h₀ d hdk)
    (fun z hz => hG z (hz.trans_le hi) d) (fun z hz => h0 z (hz.trans_le hi))
    (fun z hz j _ => hp z (hz.trans_le hi) _ ((Nat.sub_le _ _).trans hdk))
    (fun z hz j hj => (hl z (hz.le.trans hi) j (hj.trans_le hdk)).mono
      (by omega) hSR le_rfl le_rfl)
  have hh : factor N d B * H ≤ factor N k B * H := by
    unfold factor
    gcongr
  exact h.mono le_rfl le_rfl hh (mul_le_mul_of_nonneg_left hh hE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Collision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single intermediate spacing works for the direct readings and the inverted readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open Refined.Cell (envelope)
open Refined.Section (Axis axis_norm)
open Refined.Congruence (Pencil)

variable {d e : ℂ} {t a : ℝ} {σ : Bool}

open Refined.Congruence (Catalog Test source source_catalog encode old straight count dodge)
open Refined.Reading (axisCenter)
open Refined.Dyadic (Spaced)
open scoped Classical

variable {m R : ℝ} {K : Finset (ℂ × ℝ)}

theorem offset (hb : 0 < b) (hl : b < 2) (hc : ‖c‖ ≤ 2)
    (hR : 24 ≤ R) (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a ∈ Icc s (2*s), Spaced K a →
      ∃ m, Clearance K c b true a m s R ∧ Clearance K c b false a m s R := by
  let C : ℝ := (K.card+39:ℝ)*39 + (K.card+39:ℝ)*39
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/100 by norm_num)),mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < (1/5)/C by positivity)),mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < b/5 by positivity))] with s hs hu hv hi a ha hk
  change 0 < s at hs
  change s < 1/100 at hu
  change s < b/5 at hi
  have hu' : s ≤ 1 := by linarith only [hu]
  have hh : (Fintype.card (Test s K ⊕ Test s K):ℝ)*s^3 ≤ 1/5 := by
    rw [Fintype.card_sum,Nat.cast_add,pow_succ,← mul_assoc,add_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add (count hs hu' K) (count hs hu' K)) hs.le).trans
      ((mul_comm C s).trans_le ((lt_div_iff₀ hC).mp hv).le)
  let P : Test s K ⊕ Test s K → ℝ → Prop :=
    Sum.elim (collision K c b true s a) (collision K c b false s a)
  obtain ⟨m,hm,h⟩ := dodge (P := P) hs hh (by
    rintro (j|j)
    · exact width hb K c true s a j
    exact width hb K c false s a j)
  have hn : 100*s ≤ 1 := by linarith only [hu]
  exact ⟨m,ready hb hl hc hs hn hi.le ha hm hk hR hr (fun j => h (.inl j)),
    ready hb hl hc hs hn hi.le ha hm hk hR hr (fun j => h (.inr j))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Background
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! The inner and outer readings use the same finite sink on the
negative first axis. Every nonnegative inner mark can only increase
the axial distance to the sink. This fixes the direction of the
crossed term in the complex Wick bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit

open NonGaussian Bridge Qualification
open StatisticalMechanics
open Collision (State)
open Collision.Fusion (A)
open Return (Active)

def sink (R : ℕ) : Site := -Pi.single 0 (R : ℤ)

def Sector (r L : ℕ) (W : Finset Site) : Prop :=
  W ⊆ box (L*r) ∧ ∀ z ∈ W, 0 ≤ z ∧ (r:ℤ) ≤ z 0

def Shell (ν : State) (r L : ℕ) (c : ℝ) : Prop :=
  ∃ W : Finset Site, Sector r L W ∧
    c * (r:ℝ)^6 * (A ν r * amplitude ν r) ≤ ∑ z ∈ W, ∑ w ∈ W, fourPoint ν 0 0 z w

def Selected (ν : State) (x : Site) (r L : ℕ) (δ : ℝ) : Prop :=
  ∃ E : Finset Site, Sector r L E ∧ δ * (r:ℝ)^3 ≤ E.card ∧
    ∀ z ∈ E, δ * amplitude ν r ≤ background ν x 0 z

variable {ν : State} {x z : Site} {W E : Finset Site} {r R L : ℕ} {δ ε : ℝ}

theorem sink_nonpos (R : ℕ) : sink R ≤ 0 := by
  intro i
  by_cases hi : i = 0 <;> simp [sink,hi]

theorem norm_sink (R : ℕ) : ‖sink R‖ = R := by
  rw [sink,norm_neg,Pi.norm_single,Int.norm_eq_abs]
  simp

theorem sink_mem (R : ℕ) : sink R ∈ box (1*R) := by
  rw [Critical.mem_box_norm,norm_sink,one_mul]

theorem far_le (hν : Active ν) (R : ℕ) (hz : 0 ≤ z) :
    twoPoint ν (sink R-z) ≤ twoPoint ν (sink R) := by
  unfold sink
  rw [hν.twoPoint_neg (Pi.single 0 (R : ℤ))]
  refine (hν.magnetic_order.le_axis_coord _ 0).trans (hν.magnetic_order.antitone ?_)
  have hh : 0 ≤ z 0 := hz 0
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.single_eq_same]
  omega

theorem Sector.subset (h : Sector r L W) (he : E ⊆ W) : Sector r L E :=
  ⟨he.trans h.1,fun z hz => h.2 z (he hz)⟩

theorem Sector.distance (h : Sector r L W) (hz : z ∈ W) : (r:ℝ) ≤ ‖z‖ := by
  have hp : (r:ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast (h.2 z hz).2
  have hn := norm_le_pi_norm z 0
  rw [Int.norm_eq_abs] at hn
  exact hp.trans ((le_abs_self _).trans hn)

theorem Sector.card_le (h : Sector r L W) (hr : 0 < r) :
    (W.card:ℝ) ≤ (2*(L:ℝ)+1)^3 * (r:ℝ)^3 := by
  refine (Nat.cast_le.mpr (Finset.card_le_card h.1)).trans ?_
  exact Stiffness.Compact.box_card_le L hr

theorem Sector.leg (h : Sector r L W) (hν : Active ν) (hr : 0 < r) (hz : z ∈ W) :
    twoPoint ν z ≤ NearLeg.factor * A ν r := by
  simpa only [sub_zero] using Ratio.Mark.short_leg hν hr (x := z) (u := 0)
    (by rw [dist_zero_right]; exact h.distance hz)

theorem Selected.enlarge (h : Selected ν x r L δ) {L' : ℕ} (hl : L ≤ L') :
    Selected ν x r L' δ := by
  obtain ⟨E,⟨he,hz⟩,hc,hh⟩ := h
  exact ⟨E,⟨he.trans (Critical.Cut.box_subset (Nat.mul_le_mul_right r hl)),hz⟩,hc,hh⟩

theorem Selected.mono (h : Selected ν x r L δ) (hν : Active ν) (he : ε ≤ δ) :
    Selected ν x r L ε := by
  obtain ⟨E,hE,hc,hh⟩ := h
  exact ⟨E,hE,(mul_le_mul_of_nonneg_right he (by positivity)).trans hc,
    fun z hz => (mul_le_mul_of_nonneg_right he (hν.amplitude_pos r).le).trans (hh z hz)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit
end

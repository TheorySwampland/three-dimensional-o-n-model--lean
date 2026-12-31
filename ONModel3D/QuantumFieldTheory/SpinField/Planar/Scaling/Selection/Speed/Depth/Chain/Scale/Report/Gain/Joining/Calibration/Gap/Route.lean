module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Decay

/-! The final pass has no child left to attach. Assign it the index of
the root, with trivial price. This makes the order of attachment an
ordinary permutation, including the case of just one child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset Network Network.Flow
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {n : ℕ} {L d : ℝ}

def extra (k : Fin n) (g : Fin n → ℝ) (l : Fin n) := if l = k then 1 else g l

theorem extra_nonneg (k : Fin n) {g : Fin n → ℝ} (h : ∀ i, 0 ≤ g i) (l : Fin n) :
    0 ≤ extra k g l := by
  unfold extra
  split
  · exact zero_le_one
  exact h l

theorem extra_prod (L : ℝ) (k : Fin n) (g : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    ∏ i, L * extra k g (e i) = L^n * ∏ i ∈ univ.erase k, g i := by
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Equiv.prod_comp e,
    ← mul_prod_erase univ (extra k g) (mem_univ k)]
  have he : extra k g k = 1 := ite_eq_left rfl
  rw [he,one_mul]
  exact congrArg (_ * ·) (prod_congr rfl fun l hl => ite_eq_right (mem_erase.mp hl).1)

variable {A Θ κ : Type} [Fintype A] [Fintype Θ] {m r : ℕ}
    {Δ u σ : ℝ} {F : Frame κ} {S : Step F u Δ σ m A Θ}

local notation "G" => Mass F u

structure Route (S : Step F u Δ σ m A Θ) (U : A → G) (L d : ℝ)
    (s : Active m S.r) (j : Fin s.val.card → Mode A) (k : Fin s.val.card)
    (y : Sweep A G m r) where
  order : Equiv.Perm (Fin s.val.card)
  mass : ℕ → ℝ
  first : mass 0 = 1
  last : mass s.val.card = (width m:ℝ)^d
  length : y.length = s.val.card
  start : y.start = input S.mark (j k)
  cost : ∀ i : Fin s.val.card, ∀ x, mass (i.val+1) * ‖(y.pass i.val).advance x‖ ≤
    L * extra k (fun l => leg S s j l U) (order i) * (mass i.val * ‖x‖)

theorem decay_of_route {b : Bundle A (Mass F u) m r S.r} {U : A → G} (hL : 0 ≤ L)
    (h : ∀ s j k, Nonempty (Route S U L d s j k (b.sweep s j (site s.val k)))) :
    Decay S b U L d := by
  intro s j k v
  obtain ⟨a⟩ := h s j k
  let g := fun l => leg S s j l U
  let price (i : ℕ) := if hi : i < s.val.card then L * extra k g (a.order ⟨i,hi⟩) else 0
  have hp (i : Fin s.val.card) : price i.val = L * extra k g (a.order i) :=
    dite_eq_left i.isLt
  have hn (i) (hi : i < s.val.card) : 0 ≤ price i := by
    rw [hp ⟨i,hi⟩]
    exact mul_nonneg hL (extra_nonneg k (fun l => leg_nonneg S s j l U) _)
  have he (i) (hi : i < s.val.card) (x) :
      a.mass (i+1) * ‖((b.sweep s j (site s.val k)).pass i).advance x‖ ≤
        price i * (a.mass i * ‖x‖) := by
    rw [hp ⟨i,hi⟩]
    exact a.cost ⟨i,hi⟩ x
  have hb := mesh_pos m
  have hz := (b.sweep s j (site s.val k)).bound price a.mass
    (by rw [a.length,a.last]; exact Real.rpow_pos_of_pos hb _)
    (by rw [a.length]; exact hn) (by rw [a.length]; exact he) v le_rfl
  rw [a.length,a.last,a.first,one_mul,a.start,← Fin.prod_univ_eq_prod_range price] at hz
  have hu : ∏ i : Fin s.val.card, price i.val =
      L^s.val.card * ∏ l ∈ univ.erase k, g l := by
    simp only [hp]
    exact extra_prod L k g a.order
  rw [hu] at hz
  exact hz.trans_eq (by rw [Real.rpow_neg hb.le]; unfold g; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Column.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Charging the recorded column

The two ends of the column are disjoint. The second comparison includes
the first end among the far sites. The resulting three bounds all use
the same measured prior and all apply in the same finite cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap.Column

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse Arm.Slot Arm.Buffer Arm.Opening

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C d a l r e : ℝ} {ω : Circle × ℂ} {z : ℂ}

variable {U P Q Z A B : Finset Sweep.Site} {T : Finset Sweep.Site → Finset Sweep.Site → ℝ}

def amount (C e : ℝ) := C * (1 + 2/e)

def Paid (U : Finset Sweep.Site) (T : Finset Sweep.Site → Finset Sweep.Site → ℝ)
    (ω : Circle × ℂ) (r e C y t : ℝ) : Prop :=
  ∀ {Z P Q : Finset Sweep.Site}, Z ⊆ U → P ⊆ U \ Z → Q ⊆ U \ Z → Disjoint P Q →
    (∀ i ∈ P, InRectangle (-(e*r)) y (2*(e*r)) t (position ω i)) →
    (∀ i ∈ Q, Outside (-(e*r)) y (2*(e*r)) t (e*r) (position ω i)) →
    info T Z P Q ≤ amount C e

theorem Layout.paid (g : Layout r a l e) (hc : 0 ≤ C) (hw : Tube.Box.Bound Λ R ω C d)
    (hd : d ≤ e*r) (y : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (2*r)) :
    ∀ᶠ n in atTop, Paid (Λ n) (R n) ω r e C y t := by
  have hp := g.thickness
  have h₁ := g.radius
  have h₂ := g.width
  filter_upwards [hw (-(e*r)) y (2*(e*r)) t (e*r) (by positivity) ht.1
    (lt_max_of_lt_left (by positivity)) hp hd] with n hn
  intro Z P Q hz hP hQ hdis hi ho
  refine (hn hz hP hQ hdis hi ho).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) hc)
  have hm : max (2*(e*r)) t ≤ 2*r :=
    max_le (by linarith only [g.control,hp]) ht.2
  exact (div_le_div_of_nonneg_right hm hp.le).trans_eq (by field_simp)

theorem split (h : Law U T) (hz : Z ⊆ U) (hd : Disjoint A B) (Q : Finset Sweep.Site) :
    info T Z (A ∪ B) Q ≤ info T Z A Q + info T Z B (A ∪ Q) := by
  have hs := h.submodular Z hz A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd,h.empty Z hz] at hs
  rw [h.info_eq hz,h.info_eq hz,h.info_eq hz,← Finset.union_assoc,Finset.union_comm B A]
  linarith only [hs]

theorem Layout.ends (g : Layout r a l e) (h : Law U T) (hz : Z ⊆ U)
    (hp : P ⊆ U \ Z) (hq : Q ⊆ U \ Z) (hd : Disjoint P Q)
    (hi : ∀ i ∈ P, position ω i ∈ lip r a e)
    (ho : ∀ i ∈ Q, position ω i ∉ prior r a e ∪ (seam r e ∪ cap r l))
    (ht : Paid U T ω r e C (r-4*(e*r)) (4*(e*r)))
    (hb : Paid U T ω r e C (-r) (4*(e*r))) :
    info T Z P Q ≤ 2 * amount C e := by
  classical
  let A := P.filter (fun i => 0 ≤ (position ω i).im)
  let B := P \ A
  have ha : A ⊆ P := Finset.filter_subset _ _
  have hu : B ⊆ P := Finset.sdiff_subset
  have hy (i) (h : i ∈ A) := (Finset.mem_filter.mp h).2
  have hm : Disjoint A B := disjoint_sdiff_self_right
  have h₁ := ht hz (ha.trans hp) hq (hd.mono_left ha)
    (fun i h => g.top_in (hi i (ha h)) (hy i h)) (fun i h => g.top_out (ho i h))
  have h₂ := hb hz (hu.trans hp) (Finset.union_subset (ha.trans hp) hq)
    (Finset.disjoint_union_right.mpr ⟨hm.symm,hd.mono_left hu⟩)
    (fun i h => g.bottom_in (hi i (hu h))
      (fun hn => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨hu h,hn⟩)))
    (fun i h => (Finset.mem_union.mp h).elim (fun hi => g.bottom_remote (hy i hi))
      (fun hi => g.bottom_out (ho i hi)))
  have hh := split h hz hm Q
  rw [show A ∪ B = P from Finset.union_sdiff_of_subset ha] at hh
  exact hh.trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap.Column
end

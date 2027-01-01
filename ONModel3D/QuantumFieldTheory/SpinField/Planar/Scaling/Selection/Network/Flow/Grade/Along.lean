module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.ReadingAll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Marked

/-! A single neighborhood suffices for every endpoint pair and every number of marked returns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mark (word view)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
  (Hall point labels point_pair Data unit_inv)
open Stress.Insertion.Radial (energy flow_vector vector_eq_state)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical RealInnerProductSpace

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Q : FieldLaw 2} {δ : ℝ}

open Mark (Book gram panel moment)
open Slot (Room Placement ValidLocal)
open Mark.Book (Remote)

variable [Fintype κ] {o : F.Tables} {t : Gain F o} {b : Book κ}
    {η : Wide} {u γ C A Δ : ℝ} {w O : Family}

open Filter
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (PointLimit point_along Marked)
open scoped Topology

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {d : I → ℝ} {P : I → FieldLaw 2}

def Along (t : Gain F o) (b : Book κ) (η : Wide) (l : Filter I)
    (k : I → Kernel 2) (d : I → ℝ) : Prop :=
  ∃ x : I → Table.Map F.Tone, Tendsto x l (𝓝 (F.slice t.sheet η.width)) ∧
  ∃ (D : I → Module.End ℝ (κ → ℝ)) (A : ℝ), ∀ᶠ i in l,
    (∀ y, gram F (law (k i) (d i)) (D i y) = y) ∧
    (∀ j m, |Book.entry (D i) j m| ≤ A) ∧
    b.Printed (law (k i) (d i)) (D i) F (t.actual η (x i))

theorem Along.samples (ha : Along t b η l k d)
    (hi : ∀ᶠ i in l, Data (P i) (k i) (d i)) (hd : Tendsto d l (𝓝 Δ)) :
    ∃ C > (0:ℝ), ∃ A : ℝ, ∀ᶠ i in l, ∃ p : Sample t b η C A Δ,
      p.K = k i ∧ p.δ = d i := by
  obtain ⟨x,hx,D,A,hu⟩ := ha
  obtain ⟨C,hC,hv⟩ := t.uniform hx
  refine ⟨C,hC,A,?_⟩
  have hc := hd.eventually (Icc_mem_nhds (sub_lt_self Δ one_pos) (lt_add_one Δ))
  filter_upwards [hu,hi,hv,hc] with i h hs hv' hc'
  exact ⟨⟨P i,k i,d i,hs,hc',D i,h.1,h.2.1,x i,h.2.2,hv'⟩,rfl,rfl⟩

theorem Along.moving (ha : Along t b η l k d)
    (hi : ∀ᶠ i in l, Data (P i) (k i) (d i)) (hd : Tendsto d l (𝓝 Δ))
    (h : Room F u η γ) (he : F.ends = b.ends) (place : Placement F u)
    (hB : 1 < F.ratio.val) (q : Layout F) :
    ∃ W : Label → Label → ℝ, (∀ x y, 0 ≤ W x y) ∧ ∀ᶠ i in l, ∀ x y n,
      ‖⟪point (k i) (d i) x,(q.scene (k i) (d i)).chain n (point (k i) (d i) y)⟫‖ ≤
        W x y * t.rate^n := by
  obtain ⟨C,hC,A,hp⟩ := ha.samples hi hd
  have hh := Sample.decays (A := A) (Δ := Δ) (t := t) h he hC.le place hB q
  unfold Decays at hh
  choose W hW hb using hh
  refine ⟨W,hW,?_⟩
  filter_upwards [hp] with i h' x y n
  obtain ⟨p,hk,hd'⟩ := h'
  rw [← hk,← hd',Real.norm_eq_abs]
  exact hb x y p n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end

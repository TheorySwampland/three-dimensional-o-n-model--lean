module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.FixedList
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Insert

/-! Restore the reference template coefficients in all real readings by the finite perturbation estimate. -/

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

theorem Along.marked (ha : Along t b η l k d)
    (s : Data Q K Δ) (hi : ∀ᶠ i in l, Data (P i) (k i) (d i))
    (hd : Tendsto d l (𝓝 Δ)) (hp : PointLimit l k K)
    (h : Room F u η γ) (he : F.ends = b.ends) (place : Placement F u)
    (q : Layout F) (hg : IsUnit (Cut.gram (labels K Δ) (q.c Δ) (q.d Δ))) :
    Marked l k d F.ratio.val (2*t.rate) (q.c Δ) (q.d Δ) := by
  obtain ⟨W,hW,hm⟩ := ha.moving hi hd h he place (Gain.large F) q
  have hx (a b : Label) := point_along s.conformal (hi.mono fun _ h => h.conformal) hd hp b a
  have hu (i j) := ((q.inward_continuous i j).tendsto Δ).comp hd
  have hv (i j) := ((q.outward_continuous i j).tendsto Δ).comp hd
  exact Perturb.fixed_list (a := q.low) (b := q.high) (x := fun i => point (k i) (d i))
    (x₀ := point K Δ) (U := fun i => q.inward (d i)) (V := fun i => q.outward (d i))
    (T := fun i => radial (k i) (d i) F.ratio.val) hx hu hv hg t.rate_pos hW hm

theorem Along.real (ha : Along t b η l k d)
    (s : Data Q K Δ) (hi : ∀ᶠ i in l, Data (P i) (k i) (d i))
    (hd : Tendsto d l (𝓝 Δ)) (hp : PointLimit l k K)
    (h : Room F u η γ) (he : F.ends = b.ends) (place : Placement F u)
    {D : Module.End ℝ (κ → ℝ)} (h₀ : ∀ y, gram F (law K Δ) (D y) = y) :
    ∃ c e : κ → Combination, IsUnit (Cut.gram (labels K Δ) c e) ∧
      Marked l k d F.ratio.val (2*t.rate) c e := by
  obtain ⟨q⟩ := layout_exists b he
  have hg := q.unit s (Gain.large F) h₀
  exact ⟨_,_,hg,ha.marked s hi hd hp h he place q hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end

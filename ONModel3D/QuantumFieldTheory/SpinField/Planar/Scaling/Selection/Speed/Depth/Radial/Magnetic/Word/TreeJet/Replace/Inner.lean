module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Frame

/-! For a template inside the mark, a test at any larger radius sees only the projected differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

variable {I : Type} {s a : Finset I} {i : I} {f g : I → Observable}

variable {z : I → Site} {l : I → ℕ}

variable (h : Frame μ z l f g D η)
include h

theorem Frame.inner (s : Finset I) (hD : 1 ≤ D) (hc : Cost C) (hC : 0 < C)
    (hn : 0 < n) (hr : ∀ i, 2 * l i ≤ n)
    (hi : ∀ i, tile z l i ⊆ box (n-1)) :
    prediction (word s (localize z f) - word s (localize z g)) n ≤
      s.card * (C * η * D^s.card) := by
  have hx (i : I) : z i ∈ box n :=
    Critical.Cut.box_subset (Nat.sub_le ..) (hi i
      (by simpa only [tile,add_zero] using (StatisticalMechanics.mem_move (z i) (0:Site)).mpr (WallGate.origin_mem (l i))))
  have hb := h.difference s
  rw [prediction_le_iff_wall hn hb.1 (hb.integrable _)
    (h.inside s (fun i => (hi i).trans (Critical.Cut.box_subset (Nat.sub_le ..))))]
  intro H hH
  have ht : IsBoundedObservable H := ⟨hH.measurable,1,hH.unit⟩
  have hh : Ready (freeCube n) z l H := by
    refine ⟨fun i => (h.leg i).positive,h.apart,fun i => (finite hn).smaller ?_,ht,fun i => ?_⟩
    · exact (Finset.map_subset_map.mpr (Critical.Cut.box_subset (Nat.sub_le ..))).trans (hi i)
    exact hH.support.mono fun _ hu he => (mem_sdiff.mp hu).2 (hi i he)
  rw [h.split s ht]
  simpa only [mul_one] using hh.compare h.original h.surrogate s hD hH.unit
    h.cap h.bounded (fun i => (h.leg i).finite hc hC (hr i) (hx i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Bound

/-! Read actual marked histories through the attachment induction, with no extra multiplicity in the payment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}

open Translation.Packet (capacity allowance)
variable {α : ℂ} {ω : Finset Site → ℂ}

open Draw (Atom atoms code label visible accepted)
variable {f₀ : Marked → ℂ} {a K : ℝ}

open Translation.Packet (grid grid_capacity)
open Attach (Layers)
variable {g₀ : Marked → ℂ}

theorem advance_eq (hr : R.parent j = Block.index 0 m) (hs : R.stops (j+1) = ∅)
    (V : Marked) :
    (Draw.advanceRegister R j m V).current (j+1) = nextMark m (R.current j) V := by
  rw [Draw.advanceRegister,Packet.current_record _ _ _ _ hs,hr,nextMark]
  rw [← Draw.code_output]
  ext
  simp only [mem_image,mem_union,mem_biUnion]

theorem layer (hH : 0 ≤ H) (hs : ∀ X ∈ S, Connected H X)
    (hj : j < n) (hb : 0 ≤ B) (hv : 0 ≤ v)
    (hk : 0 ≤ K) (ha : Precision.Count.constant H * exp (2-a) ≤ 1/2)
    (hw : ∀ X ∈ S, ‖ω X‖ * exp (a*(X.card-1:ℕ)) ≤ K)
    (hK : allowance m H * K ≤ v*(1/4)^j)
    (more : ∀ V ∈ branches m H S (R.current j),
      Layers ℓ n (capacity H) B c v (j+1) (Draw.advanceRegister R j m V) (f₀ V) (g₀ V)) :
    Layers ℓ n (capacity H) B c v j R (collected m H S (R.current j) ω f₀)
      (kept m H S (R.current j) ω g₀ ℓ j) := by
  have hc := grid_capacity (visible S m) hH
  rw [coded,Draw.accepted_eq S m hH,kept_eq hH]
  refine Layers.packed (Y := Attach.send R j (label m)) (d := fun i : Atom => i.1.card)
    hj hc (fun _ hi => Draw.label_card hi _)
    (fun i hi => (Packet.send_size R j (label m) i).trans (Draw.label_card hi _))
    (fun y => ?_) ?_
  · refine le_trans (le_of_eq ?_) ((atom_bound hs hk ha hw y).trans hK)
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp only [mem_filter]
  intro V _ _
  by_cases hh : V ∈ (branches m H S (R.current j)).image Draw.code
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    rw [pull_code hp,pull_code hp]
    exact more p hp
  rw [pull,pull,dite_eq_right hh,dite_eq_right hh]
  exact Packet.zero_layers hc hb hv hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end

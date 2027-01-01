module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Correct

/-! Check the two sides of a cut. The discounted pairing cancels against the single mark removed by splitting, including the case of a terminal interior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Passage (SiteOpen)

variable {D : Bool → Kernel} {d : Vector F} {A : Dual F} {W V : Values}
    {p : Place} {j : Bool} {a₀ : Wide} {z f : Table.Map Flow.Family}

namespace Correct

variable (ih : Correct F K u r a₀ c W d A n D)
    (h : SiteOpen F K u r X (n+1) p.2.1 p.2.2) (hb : p ∈ blocked F)
    (hs : Start.Contact.Setup F T u) (ha : a₀.val ≤ p.1.val)
    (hv : Reads F u r X j p.1 f c V) (hz : Scalar F a₀ z c W) (b : Pair F)

include ih h hb hs ha hv hz

theorem left (hi : p ∈ inside F) :
    carry F j p * (c * branch F j K a₀ b D z true f p) =
      amount c p.2.1 * (openValue F W d A n W (inner F b p) p.2.2 * V (outer F b p)) := by
  obtain ⟨x,_,_,_,hx⟩ := h.inner hs.fit hb hs.templates hi
  obtain ⟨_,_,hcut,_⟩ := h.cut hs.fit hb
  have hh := ih true (nextIn F a₀ b p) {x} (hx b.1) le_rfl W z (plain_reads hz)
  have ho := hv (outer F b p) (h.registered.outer hs.fit hs.templates hcut b.2).1
  have hp := carry_pos F j p
  rw [branch_in,trim,ite_eq_left (split_left h hs.fit hb hs.small ha hi b j),splitRatio]
  simp only [ite_true]
  calc
    _ = c * ((carry F true (nextIn F a₀ b p) * D true z (nextIn F a₀ b p)) *
        (price F j p.1 (outer F b p) * f (outer F b p))) := by field_simp
    _ = _ := by
      rw [hh,ho,← split_marks h hs.fit hb b c]
      simp only [nextIn]
      ring

theorem right (hi : p ∉ inside F) :
    carry F j p * (c * branch F j K a₀ b D z false f p) =
      amount c p.2.1 * (W (inner F b p) * openValue F W d A n V (outer F b p) p.2.2) := by
  have ho : (F.gate (node p)).2.val ≤ radius (p.2.2.1-(F.gate (node p)).1) := le_of_not_gt hi
  have hh := ih j (nextOut F b p) X (h.outer hs.fit hb hs.templates ho b.2) ha V f hv
  have ht := hz (inner F b p) ((h.opening hb).closed b.1 true)
  have hp := carry_pos F j p
  rw [branch_out,trim,ite_eq_left (split_right h hs.fit hb hs.small ha hi b j),splitRatio]
  simp only [Bool.false_eq_true,ite_false]
  calc
    _ = c * ((price F true a₀ (inner F b p) * z (inner F b p)) *
        (carry F j (nextOut F b p) * D j f (nextOut F b p))) := by field_simp
    _ = _ := by
      rw [hh,ht,← split_marks h hs.fit hb b c]
      simp only [nextOut]
      ring

end Correct

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end

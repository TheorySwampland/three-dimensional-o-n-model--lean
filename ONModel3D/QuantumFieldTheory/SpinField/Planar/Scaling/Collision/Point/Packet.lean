module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Definition

/-! Build lists of localized sampling windows. A smooth window can be
added at either end of a packet, including a packet containing a point
mass. Its collision estimate is uniform in the other site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)
open scoped Topology

variable {L L' : Filter Stage} {P : Stage → List Dose} {X : List (Point 2)}
    {v : Stage → Dose} {x : Point 2}

theorem Packet.mono (h : Packet L P X) (hl : L' ≤ L) : Packet L' P X where
  length := h.length.filter_mono hl
  prob := h.prob.filter_mono hl
  located ε hε := (h.located ε hε).filter_mono hl
  small := h.small.filter_mono hl

theorem packet_nil (L : Filter Stage) : Packet L (fun _ => []) [] where
  length := Eventually.of_forall fun _ => rfl
  prob := Eventually.of_forall fun _ w hw => (List.not_mem_nil hw).elim
  located _ _ := Eventually.of_forall fun _ _ hp => by
    rw [List.forall₂_nil_left_iff.mp hp]
    exact List.Forall₂.nil
  small := Eventually.of_forall fun _ => List.Pairwise.nil

theorem Packet.reverse (h : Packet L P X) :
    Packet L (fun a => (P a).reverse) X.reverse where
  length := h.length.mono fun _ ha => by simp only [List.length_reverse,ha]
  prob := h.prob.mono fun _ ha w hw => ha w (List.mem_reverse.mp hw)
  located ε hε := by
    filter_upwards [h.located ε hε] with a ha p hp
    have hr : Picks (P a) p.reverse := by
      simpa only [Picks,List.reverse_reverse] using List.rel_reverse hp
    simpa only [List.reverse_reverse] using List.rel_reverse (ha _ hr)
  small := by
    filter_upwards [h.small] with a ha
    exact List.pairwise_reverse.mpr (ha.imp fun {_ _} he => (near_symm _ _ _ _).le.trans he)

theorem Smooth.near_le (hv : Smooth L v x) :
    ∀ᶠ a in L, ∀ w : Dose, Prob w → near a.2 (a.1^2) (v a) w ≤ 125 * a.1^3 := by
  filter_upwards [hv.small] with a ha w hw
  have h₁ := hw.2
  simp only [sum,mul_one] at h₁
  rw [near_symm,near,sum]
  refine le_trans (b := (∑ i ∈ w.support, w i) * (125 * a.1^3)) ?_ (by rw [h₁,one_mul])
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw.1 i)
  simp_rw [dist_comm (point a.2 i)]
  exact ha i

theorem Smooth.cons (hv : Smooth L v x) (hp : Packet L P X) :
    Packet L (fun a => v a :: P a) (x :: X) where
  length := hp.length.mono fun _ ha => by simp only [List.length_cons,ha]
  prob := by
    filter_upwards [hv.prob,hp.prob] with a ha ht w hw
    exact (List.mem_cons.mp hw).elim (fun he => he.symm ▸ ha) (ht w)
  located ε hε := by
    filter_upwards [hv.located ε hε,hp.located ε hε] with a h₁ h₂ p hs
    obtain ⟨i,q,hi,hq,rfl⟩ := hs.exists_cons
    exact List.Forall₂.cons (h₁ i hi) (h₂ q hq)
  small := by
    filter_upwards [hv.near_le,hp.prob,hp.small] with a h₁ h₂ h₃
    exact List.pairwise_cons.mpr ⟨fun w hw => h₁ w (h₂ w hw),h₃⟩

theorem Packet.snoc (hp : Packet L P X) (hv : Smooth L v x) :
    Packet L (fun a => P a ++ [v a]) (X ++ [x]) := by
  simpa only [List.reverse_cons,List.reverse_reverse] using (hv.cons hp.reverse).reverse

theorem Smooth.replicate (hv : Smooth L v x) (k : ℕ) :
    Packet L (fun a => List.replicate k (v a)) (List.replicate k x) := by
  induction k with
  | zero => exact packet_nil L
  | succ k ih => simpa only [List.replicate_succ] using hv.cons ih

theorem packet_map {I : Type} {v : I → Stage → Dose} {x : I → Point 2}
    (h : ∀ i, Smooth L (v i) (x i)) (p : List I) :
    Packet L (fun a => p.map (fun i => v i a)) (p.map x) := by
  induction p with
  | nil => exact packet_nil L
  | cons i p ih => exact (h i).cons ih

theorem packet_atom {u : Stage → Site}
    (hu : Tendsto (fun a => point a.2 (u a)) L (𝓝 x)) :
    Packet L (fun a => [atom (u a)]) [x] where
  length := Eventually.of_forall fun _ => rfl
  prob := Eventually.of_forall fun a w hw => (List.mem_singleton.mp hw).symm ▸ atom_prob (u a)
  located ε hε := by
    filter_upwards [Metric.tendsto_nhds.mp hu _ hε] with a ha p hp
    obtain ⟨i,q,hi,hq,rfl⟩ := hp.exists_cons
    rw [atom,Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hi
    rw [hi,List.forall₂_nil_left_iff.mp hq]
    exact List.Forall₂.cons ha List.Forall₂.nil
  small := Eventually.of_forall fun _ => List.pairwise_singleton _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

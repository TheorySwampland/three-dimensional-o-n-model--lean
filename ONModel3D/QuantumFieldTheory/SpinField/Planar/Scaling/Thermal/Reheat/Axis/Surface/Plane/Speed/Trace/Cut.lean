module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Cut

/-! Move two finite observations to opposite sides of a reflecting
plane in a single row. Stationarity and reflection positivity suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Trace

open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open Stress.Fixed.Construction.Mesh.Rotation.Cone
open Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open MeasureTheory Filter
open scoped Topology ComplexConjugate

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}

theorem shifted (hν : IsReflectionPositiveState ν.toMeasure) (u : Site) :
    MeasurePreserving (Posterior.shift u) ν.toMeasure ν.toMeasure := hν.stationary u

theorem local_move (h : Local ν F) (hν : IsReflectionPositiveState ν.toMeasure) (w : Site) :
    Local ν (move w F) := by
  obtain ⟨A,ha,hf⟩ := h
  exact ⟨_,ha.image (w + ·),hf.pullback (θ := (w + ·)) (hν.stationary w)⟩

theorem local_flip (h : Local ν F) (hν : IsReflectionPositiveState ν.toMeasure) (N : Normal) :
    Local ν (Diagonal.flip N F) := by
  obtain ⟨A,ha,hf⟩ := h
  exact ⟨_,ha.image _,hf.pullback (N.mirror_preserving hν 0)⟩

theorem side_move (h : Side ν N F) (hν : IsReflectionPositiveState ν.toMeasure)
    (hw : N.ht w = 0) : Side ν N (move w F) := by
  obtain ⟨A,ha,hs,hf⟩ := h
  refine ⟨_,ha.image (w + ·),?_,hf.pullback (θ := (w + ·))
    (hν.stationary w)⟩
  rintro _ ⟨x,hx,rfl⟩
  change 0 ≤ N.ht (w+x)
  rw [map_add,hw,zero_add]
  exact hs hx

theorem trace_swap (hν : IsReflectionPositiveState ν.toMeasure) (v w : Site)
    (F G : Observable) (s t : ℤ) : trace ν v w F G (-s) t = trace ν v (-w) G F s t := by
  let u := s • v + t • (-w)
  have he := (shifted hν u).integral_comp'
    (fun σ => F σ * move ((-s) • v + t • w) G σ)
  rw [trace, ← he]
  change (∫ σ, move u F σ * move u (move ((-s) • v + t • w) G) σ ∂ν.toMeasure) = _
  rw [move_move, show u + ((-s) • v + t • w) = 0 by
    unfold u; rw [smul_neg, neg_smul]; abel, move_zero]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem row_translate (hν : IsReflectionPositiveState ν.toMeasure) (hw : N.ht w = 0)
    (F G : Observable) (n : ℕ) (a b : ℤ) :
    Diagonal.row ν N (move (b • w) F) (move (a • w) G) n =
      trace ν N.v w (Diagonal.flip N G) F n (b-a) := by
  let u := (n:ℤ) • N.v - a • w
  have hm (σ : SpinConfiguration 2) :
      move (a • w) G ((QFTInfra.LatticeMaximalCorrelation.translate u σ) ∘ N.mirror (-(n:ℤ))) = Diagonal.flip N G σ := by
    unfold move Diagonal.flip
    rw [Function.comp_apply]
    apply congrArg G
    funext z
    change σ (u + N.mirror (-(n:ℤ)) (a • w + z)) = σ (N.mirror 0 z)
    apply congrArg σ
    rw [N.mirror_eq, N.mirror_zero, map_add, map_zsmul, hw, smul_zero, zero_add,neg_smul]
    unfold u
    abel
  have he := (shifted hν u).integral_comp'
    (fun σ => move (b • w) F σ * move (a • w) G (σ ∘ N.mirror (-(n:ℤ))))
  rw [Diagonal.row,Transfer.reflect, ← he,trace]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change move u (move (b • w) F) σ *
    move (a • w) G ((QFTInfra.LatticeMaximalCorrelation.translate u σ) ∘ N.mirror (-(n:ℤ))) = _
  rw [hm,move_move, show u + b • w = (n:ℤ) • N.v + (b-a) • w by
    unfold u; rw [sub_smul]; abel, mul_comm]

theorem trace_move (hν : IsReflectionPositiveState ν.toMeasure)
    (v w : Site) (F G : Observable) (k s t : ℤ) :
    trace ν v w (move (-(k • v)) F) (move (k • v) G) s t =
      trace ν v w F G (k+k+s) t := by
  rw [trace,trace]
  have he := (shifted hν (k • v)).integral_comp'
    (fun σ => move (-(k • v)) F σ * move (s • v + t • w) (move (k • v) G) σ)
  rw [← he]
  change (∫ σ, move (k • v) (move (-(k • v)) F) σ *
    move (k • v) (move (s • v + t • w) (move (k • v) G)) σ ∂ν.toMeasure) = _
  rw [move_move, add_neg_cancel,move_zero,move_move,move_move]
  rw [show k • v + (s • v + t • w) + k • v = (k+k+s) • v + t • w by
    rw [add_smul,add_smul]; abel]

/-- A common positive delay works for every transverse translation. -/
theorem cut (hν : IsReflectionPositiveState ν.toMeasure) (N : Normal)
    (hF : Local ν F) (hG : Local ν G) :
    ∃ (m : ℕ) (A B : Observable), Side ν N A ∧ Side ν N B ∧
      ∀ (w : Site) (n : ℕ) (j : ℤ),
        trace ν N.v w F G (m+n : ℤ) j = trace ν N.v w (Diagonal.flip N B) A n j := by
  obtain ⟨U,hu,hf⟩ := hF
  obtain ⟨V,hv,hg⟩ := hG
  obtain ⟨a,ha⟩ := (hu.image N.ht).bddAbove
  obtain ⟨b,hb⟩ := (hv.image N.ht).bddBelow
  let k := a.natAbs + b.natAbs
  have hra : a ≤ 2*(k:ℤ) := by unfold k; omega
  have hrb : -(2*(k:ℤ)) ≤ b := by unfold k; omega
  let v := (k:ℤ) • N.v
  have hz : N.ht v = 2*(k:ℤ) := by
    unfold v
    rw [map_zsmul,N.ht_v,smul_eq_mul,mul_comm]
  let A := move v G
  let B := Diagonal.flip N (move (-v) F)
  refine ⟨k+k,A,B,?_,?_,?_⟩
  · refine ⟨_,hv.image (v+·),?_,hg.pullback (θ := (v+·))
      (hν.stationary _)⟩
    rintro _ ⟨x,hx,rfl⟩
    have hl : b ≤ N.ht x := hb ⟨x,hx,rfl⟩
    change 0 ≤ N.ht (v+x)
    rw [map_add,hz]
    omega
  · have hf' := hf.pullback (θ := (-v+·)) (hν.stationary (-v))
    refine ⟨_,(hu.image (-v+·)).image (N.mirror 0),?_,
      hf'.pullback (N.mirror_preserving hν 0)⟩
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hl : N.ht x ≤ a := ha ⟨x,hx,rfl⟩
    change 0 ≤ N.ht (N.mirror 0 (-v+x))
    rw [N.ht_mirror,map_add,map_neg,hz]
    omega
  · intro w n j
    unfold B
    rw [Diagonal.flip_flip,Nat.cast_add]
    exact (trace_move hν N.v w F G k n j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Trace
end

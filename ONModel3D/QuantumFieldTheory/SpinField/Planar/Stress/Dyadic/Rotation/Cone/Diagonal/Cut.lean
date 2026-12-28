module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Local

/-! # Translating two fixed local observables onto opposite sides of a cut -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory Filter
open scoped Topology ComplexConjugate

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}

theorem trace_flip (ν : Grid.Law) (v w : Site) (F G : Observable) (s t : ℤ) :
    trace ν v w F G s t = trace ν w v F G t s := by
  rw [trace, trace, add_comm]

/-- The common transverse shift drops out. The surviving displacement
is the difference of the two translation indices. -/
theorem row_translate (hν : IsFreeBoundaryState betaChi ν) (hw : N.ht w = 0)
    (F G : Observable) (n : ℕ) (a b : ℤ) :
    row ν N (move (b • w) F) (move (a • w) G) n =
      trace ν N.v w (flip N G) F n (b-a) := by
  let u := (n:ℤ) • N.v - a • w
  have hm (σ : SpinConfiguration 2) :
      move (a • w) G ((QFTInfra.LatticeMaximalCorrelation.translate u σ) ∘ N.mirror (-(n:ℤ))) = flip N G σ := by
    unfold move flip
    rw [Function.comp_apply]
    apply congrArg G
    funext z
    change σ (u + N.mirror (-(n:ℤ)) (a • w + z)) = σ (N.mirror 0 z)
    apply congrArg σ
    rw [N.mirror_eq, N.mirror_zero, map_add, map_zsmul, hw, smul_zero, zero_add,neg_smul]
    unfold u
    abel
  have he := (Posterior.shift_preserving hν u).integral_comp'
    (fun σ => move (b • w) F σ * move (a • w) G (σ ∘ N.mirror (-(n:ℤ))))
  rw [row,Transfer.reflect, ← he,trace]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change move u (move (b • w) F) σ *
    move (a • w) G ((QFTInfra.LatticeMaximalCorrelation.translate u σ) ∘ N.mirror (-(n:ℤ))) = _
  rw [hm,move_move, show u + b • w = (n:ℤ) • N.v + (b-a) • w by
    unfold u; rw [sub_smul]; abel, mul_comm]

theorem flip_flip (N : Normal) (F : Observable) : flip N (flip N F) = F := by
  funext σ
  apply congrArg F
  funext t
  exact congrArg σ (N.mirror_mirror 0 t)

theorem trace_move (hν : IsFreeBoundaryState betaChi ν)
    (v w : Site) (F G : Observable) (k s t : ℤ) :
    trace ν v w (move (-(k • v)) F) (move (k • v) G) s t =
      trace ν v w F G (k+k+s) t := by
  rw [trace,trace]
  have he := (Posterior.shift_preserving hν (k • v)).integral_comp'
    (fun σ => move (-(k • v)) F σ * move (s • v + t • w) (move (k • v) G) σ)
  rw [← he]
  change (∫ σ, move (k • v) (move (-(k • v)) F) σ *
    move (k • v) (move (s • v + t • w) (move (k • v) G)) σ ∂ν.toMeasure) = _
  rw [move_move, add_neg_cancel,move_zero,move_move,move_move]
  rw [show k • v + (s • v + t • w) + k • v = (k+k+s) • v + t • w by
    rw [add_smul,add_smul]; abel]

/-- A common positive delay works for every transverse translation. -/
theorem cut (hν : IsFreeBoundaryState betaChi ν) (N : Normal)
    (hF : Local ν F) (hG : Local ν G) :
    ∃ (m : ℕ) (A B : Observable), Side ν N A ∧ Side ν N B ∧
      ∀ (w : Site) (n : ℕ) (j : ℤ),
        trace ν N.v w F G (m+n : ℤ) j = trace ν N.v w (flip N B) A n j := by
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
  let B := flip N (move (-v) F)
  refine ⟨k+k,A,B,?_,?_,?_⟩
  · refine ⟨_,hv.image (v+·),?_,hg.pullback (θ := (v+·))
      ((Threshold.reflected hν).1.stationary _)⟩
    rintro _ ⟨x,hx,rfl⟩
    have hl : b ≤ N.ht x := hb ⟨x,hx,rfl⟩
    change 0 ≤ N.ht (v+x)
    rw [map_add,hz]
    omega
  · have hf' := hf.pullback (θ := (-v+·)) ((Threshold.reflected hν).1.stationary (-v))
    refine ⟨_,(hu.image (-v+·)).image (N.mirror 0),?_,
      hf'.pullback (N.mirror_preserving (Threshold.reflected hν).1 0)⟩
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hl : N.ht x ≤ a := ha ⟨x,hx,rfl⟩
    change 0 ≤ N.ht (N.mirror 0 (-v+x))
    rw [N.ht_mirror,map_add,map_neg,hz]
    omega
  · intro w n j
    unfold B
    rw [flip_flip,Nat.cast_add]
    exact (trace_move hν N.v w F G k n j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end

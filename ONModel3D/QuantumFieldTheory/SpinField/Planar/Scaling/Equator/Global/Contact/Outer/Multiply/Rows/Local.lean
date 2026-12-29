module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reduce

/-! A joint quantum reading can be tested at fixed precision on each
physical row. The high-digit projection is removed before testing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Matrix UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator Topology

open Recover

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {A : Sites} {k : ℕ → ℕ}
    {P : Patch} {h : ∀ᶠ p in V, P.bits p ⊆ Patch.total p}
    {X Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

theorem region_star (hx : X ∈ region V P h) : star X ∈ region V P h := by
  obtain ⟨B,hB,rfl⟩ := mem_region.mp hx
  exact ⟨dagger B,on_adjoint hB,Ultra.operator_adjoint V (.of_forall fun _ => rfl)⟩

theorem region_sub (hx : X ∈ region V P h) (hy : Y ∈ region V P h) :
    X - Y ∈ region V P h := by
  obtain ⟨B,hB,rfl⟩ := mem_region.mp hx
  obtain ⟨C,hC,rfl⟩ := mem_region.mp hy
  refine mem_region.mpr ⟨B-C,?_,?_⟩
  · filter_upwards [hB,hC] with p ⟨hs,b,hb⟩ ⟨_,c,hc⟩
    refine ⟨hs,b-c,?_⟩
    change B.val p - C.val p = _
    rw [hb,hc,← Edge.regionHom_apply,← Edge.regionHom_apply,← map_sub,Edge.regionHom_apply]
  · apply Ultra.operator_ext
    intro x
    rw [_root_.sub_apply,Ultra.operator_vector,Ultra.operator_vector,
      Ultra.operator_vector,← map_sub]
    rfl

theorem region_error (hx : X ∈ region V P h) :
    star (X - 1) * (X - 1) ∈ region V P h := by
  have hz := region_sub hx (region V P h).one_mem
  exact (region V P h).mul_mem (region_star hz) hz

theorem patch_fit (hV : (V : Filter Index) ≤ mesh U) (A : Sites) :
    ∀ᶠ p in V, (patch A).bits p ⊆ Patch.total p :=
  (fit hV A (fun _ => 0)).mono fun _ hp => hp.2

theorem low_on (hV : (V : Filter Index) ≤ mesh U) (T : Table (low A k)) :
    Wave.On V (patch A) T.family :=
  T.on_patch ((fit hV A k).mono fun _ hp => ⟨low_bits hp.1,hp.2⟩)

theorem low_mem (hV : (V : Filter Index) ≤ mesh U) (T : Table (low A k)) :
    T.read V ∈ region V (patch A) (patch_fit hV A) :=
  ⟨T.family,low_on hV T,rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {Ω : H} {M B : VonNeumannAlgebra H}

theorem of_low (hU : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter Index) ≤ mesh U)
    (hΩ : S Ω = Ultra.vector V Wave.state)
    (hcyc : Dense {y : H | ∃ R : H →L[ℂ] H, R ∈ B ∧ y = R Ω})
    (hc : ∀ Z ∈ region V (patch A) (patch_fit hV A), pullback S Z ∈ B.commutant)
    (hy : ∀ Z ∈ region V (patch A) (patch_fit hV A), Commute Z Y)
    (hl : ∀ k : ℕ → ℕ, ∀ T : Table (low A k), Local S M Y (T.read V))
    {Z : Ultra.operators Wave.Layer} (hz : Wave.On V (patch A) Z) :
    Local S M Y (Ultra.operator V Z) := by
  obtain ⟨d,hd⟩ := exists_budget A
  obtain ⟨T,hT⟩ := compressed hV hz d
  have hq : (trim A d).read V ∈ region V (patch A) (patch_fit hV A) :=
    ⟨_,trim_on hV A d,rfl⟩
  have hv : (trim A d).read V (S Ω) = S Ω := by
    rw [hΩ,trim_vacuum hV (hd.mono_left hU)]
  exact Local.of_trim (trim_star hV A d) hT
    (fixed_of_cyclic hcyc (hc _ (region_error hq)) hv) (hy _ hq) (hl d T)

theorem of_insertions (hV : (V : Filter Index) ≤ mesh U)
    (hΩ : S Ω = Ultra.vector V Wave.state)
    (hcyc : Dense {y : H | ∃ R : H →L[ℂ] H, R ∈ B ∧ y = R Ω})
    (hc : ∀ Z ∈ region V (patch A) (patch_fit hV A), pullback S Z ∈ B.commutant)
    (hy : ∀ Z ∈ region V (patch A) (patch_fit hV A), Commute Z Y)
    (hi : ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ → ℕ) (P : Table (low A d)),
      ‖P.read V‖ ≤ 1 ∧ IsSelfAdjoint (P.read V) ∧
      ‖Ultra.vector V Wave.state - P.read V (Ultra.vector V Wave.state)‖ ≤ ε ∧
      Local S M Y (P.read V * X * P.read V)) : Local S M Y X := by
  apply Local.of_vacuum_cut hcyc
  intro ε hε
  obtain ⟨d,T,hb,ht,hv,hl⟩ := hi ε hε
  have hm := low_mem hV T
  exact ⟨_,hb,ht,hy _ hm,hl,hc _ (region_error hm),by rw [hΩ]; exact hv⟩

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end

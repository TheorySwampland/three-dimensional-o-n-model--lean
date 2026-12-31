module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Placement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Modulus
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Window

/-! Uniform pointwise agreement of the two placements on separated triples. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Stress Filter
open Placement

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

theorem Sequence.placement (b : Insertion.Base ν S hS p) (s : Sequence ν) (hs : s.Bounds)
    (_ht : Turn s) (K : ℕ) (hK : 1 ≤ K) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), ∀ z ∈ box (K*s.n i),
      δ*s.n i ≤ ‖x-y‖ → δ*s.n i ≤ ‖x-z‖ → δ*s.n i ≤ ‖y-z‖ → ∀ j : Fin 3,
      |Mark.gap (s.law i) (dipole (s.a i) (s.b i)) z j (dipole x y)| ≤
        ε * s.L i ^ 4 * Unit.p ν (s.n i) * s.N i := by
  obtain ⟨M,hM,hd⟩ := row_data b s hs K
  obtain ⟨t,ht,hw⟩ := windows hδ
  obtain ⟨θ,hθ,hmove⟩ := modulus b ht hM (half_pos hε)
  obtain ⟨a,ha,hr⟩ := hw θ hθ
  obtain ⟨c,hc,hm⟩ := mean_small b ha hM (half_pos hε)
  filter_upwards [hd,s.late.eventually hr,hs.mass.eventually_le_const zero_lt_one,
    hs.bond K hK c hc] with i hi hh hmass hb x hx y hy z hz hxy hxz hyz j
  obtain ⟨r,l,hl,hlr,hlθ,hla,hrt,hrn,hrδ⟩ := hh
  have h₁ := hmove _ _ _ (by omega) hlr hrn hrt hlθ hmass _ _ _ _ hi _ _ _
    (Placement.inside hx hy hz hxy hxz hyz (by omega) hrn hrδ) j
  have h₂ : Mark.triple ((K+1)*s.n i) l x y z :=
    Placement.inside hx hy hz hxy hxz hyz (r := 2*l+1) (by omega) (by omega)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : 2*l+1 ≤ r))
      (by norm_num : (0:ℝ) ≤ 16)).trans hrδ)
  have h₃ := hb _ hz j
  rw [Sequence.l,Truncate.IR.response,abs_div,abs_of_pos (s.norm i),
    div_le_iff₀ (s.norm i)] at h₃
  have h₄ := hm _ _ hl (by omega) hla hmass _ _ _ _ hi _ _ _ h₂ j ((le_abs_self _).trans h₃)
  let f (u v : Site) := Mark.gap (s.law i) (dipole (s.a i) (s.b i)) z j (dipole (x+u) (y+v))
  have h₅ := at_center (f := f) (l := l) (a := ε/2 * s.L i ^ 4 * Unit.p ν (s.n i) * s.N i)
    (by simpa only [f,add_zero,Sequence.L,Sequence.β] using h₁) h₄
  simp only [f,add_zero] at h₅
  exact h₅.trans_eq (by unfold Sequence.L Sequence.β; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

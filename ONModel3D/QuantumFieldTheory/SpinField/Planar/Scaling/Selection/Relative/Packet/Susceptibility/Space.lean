module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Susceptibility.Space.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Piece

/-! Sum the layer bounds first at each lattice site. The same
summable spatial majorant then controls the susceptibility by one
weighted test norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility

open Critical Filter MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open LocalTest (regular)
open Meet.Reading.Orbit.Moment
open Meet.Restart.Layer (shiftMap slice_hasSum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Module
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

theorem reads (hh : Homogeneous q) (g : regular hk) {p C : ℝ} (hp : 3 < p)
    (hC : 0 ≤ C) (k : ℕ) (h : ∀ (f : regular hk) (n : ℕ) (i : Site),
      |⟪(piece f n).val,(shiftMap hk hh i g).val⟫| ≤
        C * (1+‖i‖)^(-p) * (Orbit.weight k n * ‖(piece f n).val‖)) :
    ∃ D, Reads hh g D ∧ Controlled D := by
  let w (i : Site) := C * (1+‖i‖)^(-p)
  have hs : Summable w := (lattice_sum hp).mul_left C
  have hn (i) : 0 ≤ w i := mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  let B (f : regular hk) (i : Site) := ⟪f.val,(shiftMap hk hh i g).val⟫
  have he (f : regular hk) (i : Site) : ‖B f i‖ ≤ w i * size hk k 2 f.val := by
    have ht := (innerSL ℝ (shiftMap hk hh i g).val).hasSum (slice_hasSum hk f)
    rw [show B f i = ⟪(shiftMap hk hh i g).val,f.val⟫ from real_inner_comm ..]
    refine ht.norm_le_of_bounded ((total hk k 2 le_rfl f).mul_left (w i)) ?_
    intro n
    rw [innerSL_apply_apply,real_inner_comm,Real.norm_eq_abs,
      price,← toReal_eLpNorm,Nat.cast_ofNat]
    simpa only [Lp.norm_def] using! h f n i
  have hb (f : regular hk) : Summable (B f) :=
    (hs.mul_right (size hk k 2 f.val)).of_norm_bounded (he f)
  let D : Dual ℝ (regular hk) :=
    { toFun := fun f => ∑' i, B f i
      map_add' := fun f g' => by
        simp only [B,Submodule.coe_add,inner_add_left]
        exact (hb f).tsum_add (hb g')
      map_smul' := fun c f => by
        simp only [B,Submodule.coe_smul_of_tower,real_inner_smul_left,RingHom.id_apply,
          smul_eq_mul,tsum_mul_left] }
  exact ⟨D,fun f => (hb f).hasSum,k,2,le_rfl,∑' i, w i,tsum_nonneg hn,
    fun f => (hb f).hasSum.norm_le_of_bounded (hs.hasSum.mul_right _) (he f)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility
end
